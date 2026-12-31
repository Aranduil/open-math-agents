import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1
/- Eighty-one labeled positions; the inequalities below use the original gcd objective. Independent @damred math with OpenAI. -/
section
/- The centered coordinates are those of the reduction. Split the ordered
sum before taking its natural-number half, then expand the common divisor
and evaluate each resulting second moment. -/

namespace DelacorteNinePhysicalMomentProof
open Finset

private theorem double {N : ℕ} (f : Fin N → Fin N → ℕ)
    (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    2 * ((∑ i, ∑ j, f i j) / 2) = ∑ i, ∑ j, f i j := by
  let g (i j : Fin N) := if i < j then f i j else 0
  have he : ∀ i j, f i j = g i j + g j i := by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [g, h, h.not_gt]
    · simp [g, hz]
    · simp [g, h, h.not_gt, hf j i]
  have h : (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, g i j := by
    simp only [he, sum_add_distrib, two_mul]
    rw [sum_comm (f := fun i j => g j i)]
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem divisors {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    (Nat.gcd (i.val+1) (j.val+1)).divisors =
      (Icc 1 (N/2)).filter (fun d => d ∣ i.val+1 ∧ d ∣ j.val+1) := by
  have hp := Nat.gcd_pos_of_pos_left (j.val+1) (Nat.succ_pos i.val)
  ext d
  rw [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hi,hj⟩,_⟩
    have hd := Nat.pos_of_dvd_of_pos hi (Nat.succ_pos _)
    have hlim (x : Fin N) (hx : d ∣ x.val+1) (h : N/2 < d) : x.val+1 = d := by
      obtain ⟨k,hk⟩ := hx
      rcases k with _|(_|k)
      · simp at hk
      · simpa using hk
      · have := Nat.mul_le_mul_left d (show 2 ≤ k+1+1 by omega)
        omega
    refine ⟨⟨hd, ?_⟩, hi,hj⟩
    by_contra! h
    exact hne (Fin.ext (by have hi₁ := hlim i hi h; have hj₁ := hlim j hj h; omega))
  · exact fun h => ⟨h.2, hp.ne'⟩

private theorem moment {N : ℕ} (s : Finset (Fin N)) (x : Fin N → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) =
      2 * ((s.card : ℤ) * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i)^2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

end DelacorteNinePhysicalMomentProof

open Finset DelacorteNinePhysicalMomentProof OMA.S_oeis_a261177

/- Adapted from the accepted general normalization, upstream proof adeb4a8e. -/
theorem DelacorteNinePhysicalMomentProof.normalized :
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n × Fin n)),
    let g : Fin (n*n) → Fin n × Fin n := fun i => σ.symm (finProdFinEquiv.symm i)
    let x := fun i => 2 * ((g i).1.val : ℤ) - (n-1 : ℤ)
    let y := fun i => 2 * ((g i).2.val : ℤ) - (n-1 : ℤ)
    4 * (val n (fun p => (finProdFinEquiv (σ p)).val + 1) : ℤ) =
      ∑ d ∈ Icc 1 (n*n/2),
        let s := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, (x i ^ 2 + y i ^ 2)) -
          (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2) := by
  intro n σ
  let e : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm.trans σ.symm
  let X (i : Fin (n*n)) := ((e i).1.val : ℤ)
  let Y (i : Fin (n*n)) := ((e i).2.val : ℤ)
  let x i := 2 * X i - ((n:ℤ)-1)
  let y i := 2 * Y i - ((n:ℤ)-1)
  let F (i j : Fin (n*n)) := Nat.gcd (i.val+1) (j.val+1) *
    ((X i-X j)^2 + (Y i-Y j)^2).toNat
  let s (d : ℕ) := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
  let D := Icc 1 (n*n/2)
  let A (i j : Fin (n*n)) := (x i - x j)^2 + (y i - y j)^2
  have hz (i) : F i i = 0 := by simp [F]
  have hs (i j) : F i j = F j i := by
    unfold F
    rw [Nat.gcd_comm, show (X i-X j)^2 = (X j-X i)^2 by ring, show (Y i-Y j)^2 = (Y j-Y i)^2 by ring]
  have hv : OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (σ p)).val + 1) = (∑ i, ∑ j, F i j) / 2 := by
    unfold OMA.S_oeis_a261177.val
    congr 1
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e]
    simp [F, X, Y, e, Nat.mod_add_div]
  have hpair (i j) : 4 * (F i j : ℤ) =
      ∑ d ∈ D, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0 := by
    by_cases h : i = j
    · subst j; simp [hz, A]
    rw [← sum_filter, ← divisors i j h, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    unfold F A x y
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by positivity)]
    ring
  dsimp only
  rw [hv]
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  have he : 2 * (↑((∑ i, ∑ j, F i j) / 2) : ℤ) = ↑(∑ i, ∑ j, F i j) := by
    exact_mod_cast DelacorteNinePhysicalMomentProof.double F hs hz
  rw [mul_left_comm, he]
  conv_lhs => simp only [Nat.cast_sum, mul_sum, hpair]
  conv_rhs => rw [mul_sum]
  rw [show (∑ i, ∑ j, ∑ d ∈ D, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0) =
      ∑ d ∈ D, ∑ i, ∑ j, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0 from by
    rw [sum_comm (s := D)]
    exact sum_congr rfl (fun _ _ => sum_comm)]
  apply sum_congr rfl
  intro d _
  have hsum : (∑ i, ∑ j, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0) =
      (d.totient : ℤ) * ∑ i ∈ s d, ∑ j ∈ s d, A i j := by
    simp only [s, sum_filter, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : d ∣ i.val+1 <;> simp [hi, mul_sum]
  rw [hsum]
  simp only [A, sum_add_distrib, moment]
  change _ = 2 * ((d.totient : ℤ) * ((↑(s d).card : ℤ) * ((∑ i ∈ s d, x i ^ 2) +
    ∑ i ∈ s d, y i ^ 2) - (∑ i ∈ s d, x i)^2 - (∑ i ∈ s d, y i)^2))
  ring
namespace DelacorteNinePhysical
open Finset OMA.S_oeis_a261177
abbrev Cell := Fin 81
abbrev Square := Fin 9 × Fin 9
abbrev Board := Equiv.Perm Cell
def grid (q : Board) : Cell ≃ Square := q.trans (finProdFinEquiv (m:=9) (n:=9)).symm
def X (i : Cell) : ℤ := 2 * (((((finProdFinEquiv (m:=9) (n:=9)).symm i : Square).1.val) : ℤ)) - 8
def Y (i : Cell) : ℤ := 2 * (((((finProdFinEquiv (m:=9) (n:=9)).symm i : Square).2.val) : ℤ)) - 8
def donors (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def charge (q : Board) (d : ℕ) : ℤ :=
 let s := donors d
 (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((X (q i)) ^ 2 + (Y (q i)) ^ 2)) -
  (∑ i ∈ s, X (q i)) ^ 2 - (∑ i ∈ s, Y (q i)) ^ 2)
def physical (q : Board) := val 9 (fun p => ((grid q).symm p).val + 1)
theorem fortyRealDivisors (q : Board) :
    4 * (physical q : ℤ) = ∑ d ∈ Icc 1 40, charge q d := by
  let σ : Equiv.Perm Square := (grid q).symm.trans (finProdFinEquiv (m:=9) (n:=9)).symm
  have v := DelacorteNinePhysicalMomentProof.normalized 9 σ
  simpa [physical,charge,donors,X,Y,σ,grid] using v
end DelacorteNinePhysical
end

section
section
namespace RealNineGridDual
open Finset
abbrev Cell := Fin 81
abbrev Board := Equiv.Perm Cell
def x (s : Cell) : ℤ := 2 * ((s.val / 9 : ℕ) : ℤ) - 8
def y (s : Cell) : ℤ := 2 * ((s.val % 9 : ℕ) : ℤ) - 8
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def mass (i : Cell) : ℤ := ∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
def moment (i s : Cell) : ℤ := mass i * (x s ^ 2 + y s ^ 2)
def scatter (d : ℕ) (q : Board) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)
def original (q : Board) : ℤ := (∑ i, moment i (q i)) - ∑ d ∈ Icc 1 40, scatter d q
abbrev Wage := ℕ → Cell → Cell → ℤ
def prize (scale : ℤ) (w : Wage) (i s : Cell) : ℤ :=
  scale * moment i s + ∑ d ∈ Icc 1 40, w d i s
def bank (scale : ℤ) (w : Wage) (q : Board) (d : ℕ) : ℤ :=
  scale * scatter d q + ∑ i, w d i (q i)

theorem exactPayroll (q : Board) (scale : ℤ) (w : Wage) :
    scale * original q = (∑ i, prize scale w i (q i)) - ∑ d ∈ Icc 1 40, bank scale w q d := by
  simp only [original, prize, bank, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
  have swap : (∑ i : Cell, ∑ d ∈ Icc 1 40, w d i (q i)) =
    ∑ d ∈ Icc 1 40, ∑ i : Cell, w d i (q i) := Finset.sum_comm
  rw [swap]
  abel

/-- All 81 row and seat prices enter exactly once. An arbitrary proposed nonoptimal dual
or a nonsharp physical invoice is sound as long as its actual inequalities are checked. -/
theorem wholeOriginalBoardCeiling (q : Board) (scale : ℤ) (w : Wage)
    (allowed : Cell → Cell → Prop) (held : ∀ i, allowed i (q i))
    (rows cols : Cell → ℤ) (lo : ℕ → ℤ)
    (priceCheck : ∀ i s, allowed i s → prize scale w i s ≤ rows i + cols s)
    (billCheck : ∀ d ∈ Icc 1 40, lo d ≤ bank scale w q d) :
    scale * original q ≤ ((∑ i, rows i) + ∑ s, cols s) - ∑ d ∈ Icc 1 40, lo d := by
  rw [exactPayroll]
  have rp := Finset.sum_le_sum (s := (univ : Finset Cell)) (fun i _ => priceCheck i (q i) (held i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp q cols] at rp
  exact sub_le_sub rp (Finset.sum_le_sum billCheck)

/-- The scaled bound is enough even if it is not precisely a multiple of the scale.
This is used on the centered objective, whose integral quarter is the pairwise score. -/
theorem upperFromScaledPhysicalGrid (q : Board) (scale cap score : ℤ)
    (positive : 0 < scale) (four : original q = 4 * score)
    (paid : scale * original q ≤ cap) (bound : cap < scale * 1195460) :
    original q ≤ 1195456 := by
  have sm : original q < 1195460 := by
    by_contra hn
    have v : 0 ≤ original q - 1195460 := by omega
    nlinarith only [mul_nonneg (le_of_lt positive) v, paid, bound]
  omega

end RealNineGridDual
end

section
namespace RealPhysicalNineAxis
open Finset
abbrev Table := Array (Array ℤ)
def get (a : Table) (j c : ℕ) : ℤ := ((a[j]?.getD #[])[c]?).getD 0
def arcCheck (n : ℕ) (rows pot : Table) : Bool :=
 (List.range n).all fun j => (List.range (8*j+1)).all fun z =>
   (List.range 9).all fun c => decide (get pot (j+1) (z+c) ≤ get pot j z + get rows j c)
def tax (rate shift : ℤ) (z : ℕ) : ℤ := rate*(shift+2*(z:ℤ))^2
def endCheck (n : ℕ) (rate shift floor : ℤ) (pot : Table) : Bool :=
 (List.range (8*n+1)).all fun z => decide (floor ≤ tax rate shift z + get pot n z - get pot 0 0)
def paid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table) : Bool :=
 arcCheck n rows pot && endCheck n rate shift floor pot

/-- Only reachable coordinate totals have to be checked. For any actual eight-grid positions,
all individual powers and all terms in its physical one-coordinate bill are paid. -/
theorem valid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table)
    (cert : paid n rate shift floor rows pot = true) (cs : ℕ → Fin 9) :
    floor ≤ tax rate shift (∑ j ∈ range n, (cs j).val) + ∑ j ∈ range n, get rows j (cs j).val := by
  have pair : arcCheck n rows pot = true ∧ endCheck n rate shift floor pot = true := by simpa [paid] using cert
  obtain ⟨stepOK, endOK⟩ := pair
  let z (j : ℕ) : ℕ := ∑ k ∈ range j, (cs k).val
  have zs (j : ℕ) : z (j+1) = z j + (cs j).val := Finset.sum_range_succ _ _
  have small (j : ℕ) : z j ≤ 8*j := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      rw [zs]
      have h := (cs j).isLt
      omega
  have inv : ∀ j ≤ n, get pot j (z j) ≤ get pot 0 0 + ∑ k ∈ range j, get rows k (cs k).val := by
    intro j
    induction j with
    | zero => intro _; simp [z]
    | succ j ih =>
      intro h
      have old := ih (by omega)
      have entry := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stepOK j
        (List.mem_range.mpr (by omega))) (z j) (List.mem_range.mpr (by have := small j; omega)))
        (cs j).val (List.mem_range.mpr (cs j).isLt)
      have hnext : get pot (j+1) (z j+(cs j).val) ≤ get pot j (z j) + get rows j (cs j).val :=
        of_decide_eq_true entry
      rw [zs, Finset.sum_range_succ]
      linarith only [old, hnext]
  have term := List.all_eq_true.mp endOK (z n) (List.mem_range.mpr (by have := small n; omega))
  have floor' : floor ≤ tax rate shift (z n) + get pot n (z n) - get pot 0 0 := of_decide_eq_true term
  change floor ≤ tax rate shift (z n) + _
  linarith only [floor', inv n le_rfl]
end RealPhysicalNineAxis
end

section
namespace RealNineGridDual.SharedBank
open Finset
def signed (a : Bool) (s : Cell) : ℤ := if a then y s else x s
def coordinate (a : Bool) (s : Cell) : Fin 9 :=
 if a then ⟨s.val % 9, Nat.mod_lt _ (by decide)⟩
 else ⟨s.val / 9, by have := s.isLt; omega⟩
theorem signedIsCoordinate (a : Bool) (s : Cell) :
 signed a s=2*((coordinate a s).val:ℤ)-8 := by cases a <;> rfl
def supported (n : ℕ) (which : ℕ → Cell) : Finset Cell := (range n).image which
def separate (n : ℕ) (which : ℕ → Cell) : Prop :=
 ∀i∈range n, ∀j∈range n, which i=which j → i=j
theorem listedSum (d n m : ℕ) (free fixed : ℕ → Cell)
    (cover : labels d = supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (different : separate n free) (differentFixed : separate m fixed)
    (v : Cell → ℤ) :
    (∑i∈labels d,v i)=(∑j∈range n,v (free j))+(∑k∈range m,v (fixed k)) := by
 rw [cover,Finset.sum_union apart]
 unfold supported
 rw [Finset.sum_image different,Finset.sum_image differentFixed]
def rowWage (n : ℕ) (free : ℕ→Cell) (rows : RealPhysicalNineAxis.Table)
    (a : Bool) (i s : Cell) : ℤ :=
 ∑j∈range n, if i=free j then RealPhysicalNineAxis.get rows j (coordinate a s).val else 0
theorem actualFees (q : Board) (n : ℕ) (free : ℕ→Cell)
    (rows : RealPhysicalNineAxis.Table) (a : Bool) :
    (∑i,rowWage n free rows a i (q i)) =
    ∑j∈range n,RealPhysicalNineAxis.get rows j (coordinate a (q (free j))).val := by
 unfold rowWage
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j hj
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem freeAxis (q : Board) (n : ℕ) (free : ℕ→Cell) (a : Bool) :
    (∑j∈range n,signed a (q (free j))) =
    2*((∑j∈range n,(coordinate a (q (free j))).val : ℕ):ℤ)-8*(n:ℤ) := by
 simp_rw [signedIsCoordinate]
 rw [Finset.sum_sub_distrib,←Finset.mul_sum]
 push_cast
 simp
 ring
/-- Same exact proof for every physical dividend, any number of actual pinned
tiles and any incoming coordinate charge. Only the finite data, not the proof
text or reconstruction of individual insertions, vary between charts. -/
theorem oneAxis (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows pot : RealPhysicalNineAxis.Table) (rate shift floor : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-8*(n:ℤ)=shift)
    (check : RealPhysicalNineAxis.paid n rate shift floor rows pot=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 9 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalNineAxis.valid n rate shift floor rows pot check cs
 rw [sum,actualFees]
 exact valid
end RealNineGridDual.SharedBank
end

section
namespace RealPhysicalNineAxis.SelfPaid
open Finset
def look (v : Array ℤ) (z : ℕ) : ℤ := v[z]?.getD 0
theorem foldMinStart (l : List ℤ) (v : ℤ) : l.foldl min v ≤ v := by
 induction l generalizing v with
 | nil => rfl
 | cons a t ih => exact (ih (min v a)).trans (min_le_left _ _)
theorem foldMinMember (l : List ℤ) (v x : ℤ) (hx : x∈l) : l.foldl min v ≤ x := by
 induction l generalizing v with
 | nil => simp at hx
 | cons a t ih =>
   rcases List.mem_cons.mp hx with same|after
   · subst x
     exact (foldMinStart t _).trans (min_le_right _ _)
   · exact ih _ after
def proposed (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) (z : ℕ) (c : Fin 9) : ℤ :=
 if c.val≤z ∧ z-c.val≤8*j then look old (z-c.val)+get rows j c.val else large
def next (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) : Array ℤ :=
 Array.ofFn fun z : Fin (8*(j+1)+1) =>
   ((List.finRange 9).map (proposed rows large j old z.val)).foldl min large
def compute (rows : Table) (large : ℤ) : ℕ→ Array ℤ
 | 0 => #[0]
 | j+1 => next rows large j (compute rows large j)
theorem oneLegalStep (rows : Table) (large : ℤ) (j z : ℕ) (hz : z≤8*j) (c : Fin 9) :
 look (compute rows large (j+1)) (z+c.val) ≤ look (compute rows large j) z + get rows j c.val := by
 have hc:=c.isLt
 have hi : z+c.val<8*(j+1)+1 := by omega
 let old:=compute rows large j
 let vals := (List.finRange 9).map (proposed rows large j old (z+c.val))
 have good : proposed rows large j old (z+c.val) c ∈ vals :=
   List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩
 have cmp:=foldMinMember vals large _ good
 have price : proposed rows large j old (z+c.val) c = look old z + get rows j c.val := by
   simp [proposed,hz]
 rw [price] at cmp
 simpa [look,compute,next,hi,vals,old] using cmp
def finalCheck (n : ℕ) (rate shift floor large : ℤ) (rows : Table) : Bool :=
 let v:=compute rows large n
 (List.range (8*n+1)).all fun z=>decide (floor≤tax rate shift z+look v z)
theorem valid (n : ℕ) (rate shift floor large : ℤ) (rows : Table) (cs : ℕ→Fin 9)
    (cert : finalCheck n rate shift floor large rows=true) :
    floor ≤ tax rate shift (∑j∈range n,(cs j).val) + ∑j∈range n,get rows j (cs j).val := by
 let z (j : ℕ):=∑k∈range j,(cs k).val
 have step (j : ℕ): z (j+1)=z j+(cs j).val := Finset.sum_range_succ _ _
 have maxZ (j : ℕ) : z j≤8*j := by
   induction j with
   | zero => simp [z]
   | succ j ih => rw [step]; have := (cs j).isLt; omega
 have paid (j : ℕ) : look (compute rows large j) (z j) ≤ ∑k∈range j,get rows k (cs k).val := by
   induction j with
   | zero => simp [compute,z,look]
   | succ j ih =>
     rw [step,Finset.sum_range_succ]
     have arc := oneLegalStep rows large j (z j) (maxZ j) (cs j)
     linarith only [arc,ih]
 have ht:=List.all_eq_true.mp cert (z n) (List.mem_range.mpr (by have := maxZ n; omega))
 have endPrice : floor≤tax rate shift (z n)+look (compute rows large n) (z n) := of_decide_eq_true ht
 change floor ≤ tax rate shift (z n) + _
 linarith only [endPrice,paid n]
end RealPhysicalNineAxis.SelfPaid
end
end

section
section
namespace RealNineGridDual.SharedBank
open Finset
theorem oneAxisWithoutPotentials (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows : RealPhysicalNineAxis.Table) (rate shift floor large : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-8*(n:ℤ)=shift)
    (check : RealPhysicalNineAxis.SelfPaid.finalCheck n rate shift floor large rows=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 9 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalNineAxis.SelfPaid.valid n rate shift floor large rows cs check
 rw [sum,actualFees]
 exact valid
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.SharedBank
open Finset
def singleAxisDue (n : ℕ) (which : Cell→ℕ) (rows : RealPhysicalNineAxis.Table)
 (axis : Bool) (i s : Cell) : ℤ :=
 if which i < n then RealPhysicalNineAxis.get rows (which i) (coordinate axis s).val else 0
theorem recoverPhysicalCoordinateTax (n : ℕ) (free : ℕ→Cell) (which : Cell→ℕ)
    (rows : RealPhysicalNineAxis.Table) (axis : Bool)
    (listIsTrue : ∀ i:Cell,∀ k:Fin n, (i=free k.val ↔ k.val=which i)) (i s:Cell) :
    rowWage n free rows axis i s = singleAxisDue n which rows axis i s := by
   unfold rowWage singleAxisDue
   have e : (∑j∈range n,if i=free j then RealPhysicalNineAxis.get rows j (coordinate axis s).val else 0)=
       ∑j∈range n,if j=which i then RealPhysicalNineAxis.get rows j (coordinate axis s).val else 0 := by
     apply Finset.sum_congr rfl
     intro j hj
     have pred : i=free j ↔ j=which i := listIsTrue i ⟨j,Finset.mem_range.mp hj⟩
     by_cases hi:i=free j
     · rw [if_pos hi,if_pos (pred.mp hi)]
     · rw [if_neg hi,if_neg (mt pred.mpr hi)]
   rw [e]
   simp
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.StaticAssignments
open Finset
def freeTiles (p : Finset Cell) : Finset Cell := univ \ p
def available (p : Finset Cell) (seat : Cell→Cell) : Finset Cell := univ \ p.image seat
theorem unusedExactly (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (fixed : ∀i∈p,q i=seat i) : (freeTiles p).image q = available p seat := by
 classical
 ext t
 constructor
 · intro h
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro bad
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp bad
   have e : j=i := q.injective ((fixed j hj).trans he)
   exact (Finset.mem_sdiff.mp hi).2 (e ▸ hj)
 · intro h
   let i:=q.symm t
   have e : q i=t := q.apply_symm_apply t
   apply Finset.mem_image.mpr ⟨i,?_,e⟩
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro hi
   have ht : t∈p.image seat := Finset.mem_image.mpr ⟨i,hi,(fixed i hi).symm.trans e⟩
   exact (Finset.mem_sdiff.mp h).2 ht
theorem actualMatchingBound (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (income : Cell→Cell→ℤ) (rows cols : Cell→ℤ) (permit : Cell→Cell→Bool)
 (fixed : ∀i∈p,q i=seat i) (legal : ∀i∈freeTiles p,permit i (q i)=true)
 (priced : ∀i∈freeTiles p,∀s∈available p seat, permit i s=true → income i s ≤ rows i+cols s) :
 (∑i,income i (q i)) ≤
 (∑i∈p,income i (seat i))+(∑i∈freeTiles p,rows i)+(∑s∈available p seat,cols s) := by
 classical
 have used:=unusedExactly q p seat fixed
 have ar (i:Cell) (h:i∈freeTiles p) : q i∈available p seat := by
   rw [←used]
   exact Finset.mem_image.mpr ⟨_,h,rfl⟩
 have lo := Finset.sum_le_sum (s:=freeTiles p) (fun i hi=>priced i hi (q i) (ar i hi) (legal i hi))
 rw [Finset.sum_add_distrib] at lo
 have same : (∑s∈available p seat,cols s)=∑i∈freeTiles p,cols (q i) := by
   rw [←used,Finset.sum_image]
   exact fun a _ b _ eq=>q.injective eq
 have frozen : (∑i∈p,income i (q i))=∑i∈p,income i (seat i) := by
   apply Finset.sum_congr rfl
   intro i hi
   rw [fixed i hi]
 have all : (∑i∈p,income i (q i))+(∑i∈freeTiles p,income i (q i))=∑i,income i (q i) :=
   Finset.sum_add_sum_compl p _
 rw [←all,frozen,same]
 linarith only [lo]
end RealNineGridDual.StaticAssignments
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure Frame where
 pinned : Finset Cell
 atSeat : Array Cell
def Frame.pos (f : Frame) (i : Cell) : Cell := f.atSeat[i.val]?.getD 0
def Frame.holds (f : Frame) (q : Board) := ∀i∈f.pinned,q i=f.pos i
def Frame.open (f : Frame) (s : Cell) : Bool := decide (s∈StaticAssignments.available f.pinned f.pos)
theorem Frame.trueFreeSeat (f:Frame) (q:Board) (h:f.holds q)
 (i:Cell) (outside:i∉f.pinned) : f.open (q i)=true := by
 unfold Frame.open
 apply decide_eq_true
 rw [←StaticAssignments.unusedExactly q f.pinned f.pos h]
 exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,rfl⟩
structure Donors where
 unpinned : Array Cell
 pinned : Array Cell
 inv : Array ℕ
def Donors.free (p:Donors) (j:ℕ) : Cell := p.unpinned[j]?.getD 0
def Donors.frozen (p:Donors) (j:ℕ) : Cell := p.pinned[j]?.getD 0
def Donors.slot (p:Donors) (i:Cell) := p.inv[i.val]?.getD p.unpinned.size
def Donors.truth (p:Donors) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported p.unpinned.size p.free ∪ supported p.pinned.size p.frozen ∧
 Disjoint (supported p.unpinned.size p.free) (supported p.pinned.size p.frozen) ∧
 separate p.unpinned.size p.free ∧ separate p.pinned.size p.frozen ∧
 (∀j∈range p.pinned.size,p.frozen j∈f.pinned) ∧
 (∀i:Cell,∀k:Fin p.unpinned.size,i=p.free k.val ↔ k.val=p.slot i)
instance Donors.decision (p:Donors) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold Donors.truth separate
 infer_instance
structure AxisPrices where
 p : Donors
 a : Bool
 rows : RealPhysicalNineAxis.Table
 shift : ℤ
 floor : ℤ
 large : ℤ
def AxisPrices.fee (v:AxisPrices) (i s:Cell) :=
 singleAxisDue v.p.unpinned.size v.p.slot v.rows v.a i s
def AxisPrices.numerics (v:AxisPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift ∧
 RealPhysicalNineAxis.SelfPaid.finalCheck v.p.unpinned.size rate v.shift v.floor v.large v.rows=true
instance AxisPrices.numericDecision (v:AxisPrices) (f:Frame) (rate:ℤ) : Decidable (v.numerics f rate) := by
 unfold AxisPrices.numerics
 infer_instance
theorem AxisPrices.truePayout (v:AxisPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (v.p.truth f d)=true) (checked : decide (v.numerics f rate)=true) :
 v.floor≤rate*(∑i∈labels d,signed v.a (q i))^2+∑i,v.fee i (q i) := by
 have hp:=of_decide_eq_true correct
 obtain ⟨cover,apart,df,dx,pinned,index⟩:=hp
 obtain ⟨shift,paid⟩:=of_decide_eq_true checked
 have z:=oneAxisWithoutPotentials q d v.p.unpinned.size v.p.pinned.size v.p.free v.p.frozen (fun j=>f.pos (v.p.frozen j)) v.a v.rows rate v.shift v.floor v.large cover apart df dx
      (fun j hj=>held _ (pinned j hj)) shift paid
 simp_rw [recoverPhysicalCoordinateTax v.p.unpinned.size v.p.free v.p.slot v.rows v.a index] at z
 exact z
end RealNineGridDual.ReifiedOriginal
end
end

section
section
namespace RealNineGridDual
open Finset
def valueAt (w : Array ℤ) (s : Cell) : ℤ := w[s.val]?.getD 0
def physicalPairBill (rate fixedX fixedY : ℤ) (w v : Array ℤ) (s t : Cell) : ℤ :=
  rate * ((fixedX+x s+x t)^2 + (fixedY+y s+y t)^2) + valueAt w s + valueAt v t
def twoRowFee (a b : Cell) (w v : Array ℤ) (i s : Cell) : ℤ :=
  (if i = a then valueAt w s else 0) + (if i = b then valueAt v s else 0)
theorem exactTwoRowPayroll (q : Board) (a b : Cell) (w v : Array ℤ) :
    (∑ i, twoRowFee a b w v i (q i)) = valueAt w (q a) + valueAt v (q b) := by
  simp [twoRowFee, Finset.sum_add_distrib]
end RealNineGridDual
end

section
namespace RealNineGridDual.SharedBank
open Finset
def pairLabels (a b : Cell) (k : ℕ) := if k=0 then a else b
def pairSeatRows (acceptA acceptB : Cell → Bool) (rate u v floor : ℤ)
    (w z : Array ℤ) (s : Cell) : Bool :=
    if acceptA s then (List.finRange 81).all fun t =>
      if acceptB t && s != t then decide (floor ≤ physicalPairBill rate u v w z s t) else true
    else true
theorem pairPhysicalSum (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (axis : Cell → ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j) :
    (∑i∈labels d,axis (q i))=(∑j∈range m,axis (chairs j))+axis (q a)+axis (q b) := by
  rw [listedSum _ _ _ _ _ cover apart different differentFixed]
  have h : (∑j∈range m,axis (q (fixed j)))=∑j∈range m,axis (chairs j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pin j hj]
  rw [h]
  simp [Finset.sum_range_succ,pairLabels] <;> ring
/-- The caller supplies only the ordinary per-seat pair inequality; both donors are
real distinct numbered tiles, with true pin offsets and actual possible chairs. -/
theorem onePair (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (acceptA acceptB : Cell→Bool) (w z : Array ℤ) (rate u v floor : ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j)
    (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v)
    (ne : a≠b) (okA : acceptA (q a)=true) (okB : acceptB (q b)=true)
    (check : ∀s:Cell, pairSeatRows acceptA acceptB rate u v floor w z s=true) :
    floor ≤ rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,twoRowFee a b w z i (q i) := by
  have sx:=pairPhysicalSum q d m a b fixed chairs x cover apart different differentFixed pin
  have sy:=pairPhysicalSum q d m a b fixed chairs y cover apart different differentFixed pin
  rw [offX] at sx
  rw [offY] at sy
  rw [sx,sy,exactTwoRowPayroll]
  have nr : q a ≠ q b := fun bad => ne (q.injective bad)
  have visible:=check (q a)
  simp only [pairSeatRows,okA,if_true] at visible
  have entry:=List.all_eq_true.mp visible (q b) (List.mem_finRange _)
  simpa [okB,nr,physicalPairBill,add_assoc] using entry
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure PairPrices where
 a : Cell
 b : Cell
 fixed : Array Cell
 wageA : Array ℤ
 wageB : Array ℤ
 offX : ℤ
 offY : ℤ
 floor : ℤ
def PairPrices.frozen (p:PairPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def PairPrices.fee (p:PairPrices) : Cell→Cell→ℤ := twoRowFee p.a p.b p.wageA p.wageB
def PairPrices.truth (p:PairPrices) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported 2 (pairLabels p.a p.b) ∪ supported p.fixed.size p.frozen ∧
 Disjoint (supported 2 (pairLabels p.a p.b)) (supported p.fixed.size p.frozen) ∧
 separate 2 (pairLabels p.a p.b) ∧ separate p.fixed.size p.frozen ∧
 (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧ p.a≠p.b ∧ p.a∉f.pinned ∧ p.b∉f.pinned
instance PairPrices.truthDecision (p:PairPrices) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold PairPrices.truth separate
 infer_instance
def PairPrices.numerics (p:PairPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
 ∀s:Cell, pairSeatRows f.open f.open rate p.offX p.offY p.floor p.wageA p.wageB s=true
instance PairPrices.numericDecision (p:PairPrices) (f:Frame) (rate:ℤ) : Decidable (p.numerics f rate) := by
 unfold PairPrices.numerics
 infer_instance
theorem PairPrices.truePayout (p:PairPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (p.truth f d)=true) (checked : decide (p.numerics f rate)=true) :
 p.floor≤rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,p.fee i (q i) := by
 obtain ⟨cover,apart,df,dx,pinned,distinct,freeA,freeB⟩:=of_decide_eq_true correct
 obtain ⟨sx,sy,rows⟩:=of_decide_eq_true checked
 exact onePair q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) f.open f.open p.wageA p.wageB rate p.offX p.offY p.floor
   cover apart df dx (fun j hj=>held _ (pinned j hj)) sx sy distinct (f.trueFreeSeat q held p.a freeA) (f.trueFreeSeat q held p.b freeB) rows
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.SharedBank
open Finset
def singleFee (a : Cell) (rate u v : ℤ) (i s : Cell) : ℤ :=
 if i=a then -(rate*((u+x s)^2+(v+y s)^2)) else 0
theorem physicalFixedTotal (q : Board) (m:ℕ) (fixed chairs : ℕ→Cell)
    (pin : ∀j∈range m,q (fixed j)=chairs j) (coord : Cell→ℤ) :
    (∑j∈range m,coord (q (fixed j)))=∑j∈range m,coord (chairs j) := by
 apply sum_congr rfl
 intro j hj
 rw [pin j hj]
theorem singlePhysicalCoordinate (q : Board) (d m : ℕ) (a : Cell)
 (fixed chairs : ℕ→Cell) (coord : Cell→ℤ)
 (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=(∑j∈range m,coord (chairs j))+coord (q a) := by
 have one : separate 1 (fun _=>a) := by
   intro i hi j hj _
   simp at hi hj
   omega
 rw [listedSum _ _ _ _ _ cover apart one differentFixed,physicalFixedTotal q m fixed chairs pin coord]
 simp [add_comm]
theorem everySingleDonorIsExact (q : Board) (d m : ℕ) (a : Cell) (fixed chairs : ℕ→Cell)
 (rate u v : ℤ) (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j)
 (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v) :
 rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,singleFee a rate u v i (q i) = 0 := by
 have sx:=singlePhysicalCoordinate q d m a fixed chairs x cover apart differentFixed pin
 have sy:=singlePhysicalCoordinate q d m a fixed chairs y cover apart differentFixed pin
 rw [offX] at sx
 rw [offY] at sy
 rw [sx,sy]
 simp [singleFee]
theorem allFrozenPhysicalCoordinate (q : Board) (d m : ℕ) (fixed chairs : ℕ→Cell)
 (coord : Cell→ℤ) (cover:labels d=supported m fixed) (different : separate m fixed)
 (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=∑j∈range m,coord (chairs j) := by
 rw [cover]
 unfold supported
 rw [Finset.sum_image different,physicalFixedTotal q m fixed chairs pin coord]
end RealNineGridDual.SharedBank
end
end

section
section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
structure FrozenPrices where
 fixed : Array Cell
 offX : ℤ
 offY : ℤ
def FrozenPrices.frozen (p:FrozenPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def FrozenPrices.anchors (p:FrozenPrices) (f:Frame) : Prop :=
 separate p.fixed.size p.frozen ∧ (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY
instance FrozenPrices.anchorDecision (p:FrozenPrices) (f:Frame) : Decidable (p.anchors f) := by
 unfold FrozenPrices.anchors separate; infer_instance
def FrozenPrices.frozenOK (p:FrozenPrices) (f:Frame) (d:ℕ) : Bool :=
 decide (p.anchors f ∧ labels d=supported p.fixed.size p.frozen)
def FrozenPrices.onlyOne (p:FrozenPrices) (f:Frame) (d:ℕ) (a:Cell) : Bool :=
 decide (p.anchors f ∧ labels d=supported 1 (fun _=>a)∪supported p.fixed.size p.frozen ∧
  Disjoint (supported 1 (fun _=>a)) (supported p.fixed.size p.frozen))
def physicalSquare (d:ℕ) (q:Board) :=
 (∑i∈labels d,x (q i))^2 + (∑i∈labels d,y (q i))^2
theorem FrozenPrices.allFixed (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ)
  (held:f.holds q) (ok:p.frozenOK f d=true) :
  physicalSquare d q=p.offX^2+p.offY^2 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover⟩:=of_decide_eq_true ok
 unfold physicalSquare
 rw [allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) x cover df (fun j hj=>held _ (pinned j hj)),sx,
     allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) y cover df (fun j hj=>held _ (pinned j hj)),sy]
theorem FrozenPrices.oneFree (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ) (a:Cell) (rate:ℤ)
 (held:f.holds q) (ok:p.onlyOne f d a=true) :
 rate*physicalSquare d q+∑i,singleFee a rate p.offX p.offY i (q i)=0 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover,apart⟩:=of_decide_eq_true ok
 exact everySingleDonorIsExact q d p.fixed.size a p.frozen (fun j=>f.pos (p.frozen j))
    rate p.offX p.offY cover apart df (fun j hj=>held _ (pinned j hj)) sx sy
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual
open Finset
end RealNineGridDual
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
inductive Tariff where
 | parity
 | frozen (p:FrozenPrices)
 | one (p:FrozenPrices) (a:Cell)
 | two (p:PairPrices)
 | axes (ax ay:AxisPrices)
def Tariff.wage (t:Tariff) (rate:ℤ) (i s:Cell) : ℤ :=
 match t with
 | .parity | .frozen _ => 0
 | .one p a => singleFee a rate p.offX p.offY i s
 | .two p => p.fee i s
 | .axes ax ay => ax.fee i s+ay.fee i s
def Tariff.floor (t:Tariff) (d:ℕ) (rate:ℤ) : ℤ := match t with
 | .parity => 0
 | .frozen p => rate*(p.offX^2+p.offY^2)
 | .one _ _ => 0
 | .two p => p.floor
 | .axes ax ay => ax.floor+ay.floor
def Tariff.accept (t:Tariff) (f:Frame) (d:ℕ) (rate:ℤ) : Bool := match t with
 | .parity => true
 | .frozen p => p.frozenOK f d
 | .one p a => p.onlyOne f d a
 | .two p => decide (p.truth f d ∧ p.numerics f rate)
 | .axes ax ay => decide (ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate)
theorem Tariff.everyFeeIsGenuine (t:Tariff) (f:Frame) (q:Board) (d:ℕ) (rate:ℤ)
 (nonneg:0≤rate) (held:f.holds q) (ok:t.accept f d rate=true) :
 t.floor d rate≤rate*physicalSquare d q+∑i,t.wage rate i (q i) := by
 cases t with
 | parity =>
    have h:0≤rate*physicalSquare d q:=mul_nonneg nonneg (by unfold physicalSquare; positivity)
    simpa [Tariff.floor,Tariff.wage] using h
 | frozen p =>
    have e:=p.allFixed f q d held ok
    simp [Tariff.floor,Tariff.wage,e]
 | one p a =>
    exact le_of_eq (p.oneFree f q d a rate held ok).symm
 | two p =>
    have checks:p.truth f d ∧ p.numerics f rate:=of_decide_eq_true ok
    exact p.truePayout f d rate q held (decide_eq_true checks.1) (decide_eq_true checks.2)
 | axes ax ay =>
    have checks : ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate :=
      of_decide_eq_true ok
    obtain ⟨axisX,axisY,axp,axc,ayp,ayc⟩:=checks
    have px:=ax.truePayout f d rate q held (decide_eq_true axp) (decide_eq_true axc)
    have py:=ay.truePayout f d rate q held (decide_eq_true ayp) (decide_eq_true ayc)
    simp only [signed,axisX,Bool.false_eq_true,if_false] at px
    simp only [signed,axisY,if_true] at py
    simp only [Tariff.floor,Tariff.wage,physicalSquare,Finset.sum_add_distrib]
    linarith only [px,py]
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
def Tariff.pays (p:Tariff) (i:Cell) : Bool := match p with
 | .parity | .frozen _ => false
 | .one _ a => i==a
 | .two p => i==p.a || i==p.b
 | .axes ax ay => decide (ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size)
theorem Tariff.nothingFromOtherTiles (p:Tariff) (r:ℤ) (i s:Cell) (h:p.pays i=false) :
 p.wage r i s=0 := by
 cases p with
 | parity => rfl
 | frozen f => rfl
 | one f a =>
    have no:i≠a:=by simpa [Tariff.pays] using h
    simp [Tariff.wage,singleFee,no]
 | two p =>
    have no:i≠p.a ∧ i≠p.b := by simpa [Tariff.pays] using h
    simp [Tariff.wage,PairPrices.fee,twoRowFee,no.1,no.2]
 | axes ax ay =>
    have z:¬(ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size) := by simpa [Tariff.pays] using h
    have x:¬ax.p.slot i<ax.p.unpinned.size:=fun bad=>z (Or.inl bad)
    have y:¬ay.p.slot i<ay.p.unpinned.size:=fun bad=>z (Or.inr bad)
    simp [Tariff.wage,AxisPrices.fee,singleAxisDue,x,y]
structure Sheet where
 frame : Frame
 scale : ℤ
 rows : Array ℤ
 cols : Array ℤ
 banks : Array Tariff
 menu : Array (Array ℕ)
 allowedSeats : Array ℕ
def Sheet.row (c:Sheet) (i:Cell) := c.rows[i.val]?.getD 0
def Sheet.col (c:Sheet) (s:Cell) := c.cols[s.val]?.getD 0
def Sheet.purse (c:Sheet) (d:ℕ) := c.banks[d]?.getD .parity
def Sheet.contributors (c:Sheet) (i:Cell) : Finset ℕ := (c.menu[i.val]?.getD #[]).toList.toFinset
def smallTotients : Array ℤ := #[0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16]
def fastPhi (d:ℕ) : ℤ := smallTotients[d]?.getD 0
theorem trueTotients : ∀j:Fin 41,(j.val.totient:ℤ)=fastPhi j.val := by decide +kernel
def Sheet.rate (c:Sheet) (d:ℕ) := c.scale*fastPhi d
def Sheet.pay (c:Sheet) (d:ℕ) (i s:Cell) := (c.purse d).wage (c.rate d) i s
def smallMasses : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
def fastMass (i:Cell) := smallMasses[i.val]?.getD 0
theorem trueMass : ∀i:Cell,mass i=fastMass i := by decide +kernel
def Sheet.exactMenu (c:Sheet) : Prop := ∀i:Cell,c.contributors i=(Icc 1 40).filter (fun d=>(c.purse d).pays i=true)
instance Sheet.menuDecidable (c:Sheet) : Decidable c.exactMenu := by unfold Sheet.exactMenu; infer_instance
def Sheet.salary (c:Sheet) (i s:Cell) :=
 c.scale*fastMass i*(x s^2+y s^2)+∑d∈c.contributors i,c.pay d i s
theorem Sheet.trueSalary (c:Sheet) (i s:Cell) (ok:decide c.exactMenu=true) :
 prize c.scale c.pay i s=c.salary i s := by
 have menu:=of_decide_eq_true ok i
 unfold prize Sheet.salary moment
 rw [trueMass,menu]
 rw [←mul_assoc]
 congr 1
 symm
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro d hd hn
 by_cases h:(c.purse d).pays i=true
 · exact (hn (Finset.mem_filter.mpr ⟨hd,h⟩)).elim
 · exact (c.purse d).nothingFromOtherTiles (c.rate d) i s (by cases hh:(c.purse d).pays i <;> simp_all)
end RealNineGridDual.ReifiedOriginal
end
end

section
section
open scoped BigOperators
open Finset
namespace OriginalNineGridArithmetic
abbrev Cell := Fin 81
abbrev Board := Equiv.Perm Cell
def column (s : Cell) : ℤ := (s.val % 9 : ℕ)
def row (s : Cell) : ℤ := (s.val / 9 : ℕ)
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def registered (q : Board) : ℤ :=
  let x (s : Fin 81) : ℤ := 2 * ((s.val / 9 : ℕ) : ℤ) - 8
  let y (s : Fin 81) : ℤ := 2 * ((s.val % 9 : ℕ) : ℤ) - 8
  let labels (d : ℕ) : Finset (Fin 81) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 81, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
def dispersion (s : Finset Cell) (f : Cell → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2
theorem translateThenDouble (s : Finset Cell) (f : Cell → ℤ) :
    dispersion s (fun i => 2 * f i - 8) = 4 * dispersion s f := by
  have ha : (∑ i ∈ s, (2 * f i - 8)) = 2 * (∑ i ∈ s, f i) - (s.card : ℤ)*8 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  have hb : (∑ i ∈ s, (2 * f i - 8)^2) =
      4 * (∑ i ∈ s,(f i)^2) - 32 * (∑ i ∈ s,f i) + (s.card : ℤ)*64 := by
    calc
      _ = ∑ i ∈ s, (4*(f i)^2 - 32*f i + 64) := by apply Finset.sum_congr rfl;intro i hi;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum];simp
  unfold dispersion
  change (s.card:ℤ)*(∑ i ∈ s,(2*f i-8)^2)-(∑i ∈ s,(2*f i-8))^2 = _
  rw [ha,hb]
  ring
theorem interchange (f : Cell → ℤ) :
    (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) * f i)
      = ∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp
def original (q : Board) : ℤ :=
  ∑ d ∈ Icc 1 40, (d.totient : ℤ) * (dispersion (labels d) (fun i => row (q i)) + dispersion (labels d) (fun i => column (q i)))
theorem genuineCenteredValueIsFourTimesAnInteger (q : Board) : registered q = 4 * original q := by
  unfold registered
  change (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((2*row (q i)-8)^2+(2*column (q i)-8)^2)) -
       (∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((∑ i ∈ labels d, (2*row (q i)-8))^2+(∑ i ∈ labels d,(2*column (q i)-8))^2)) = _
  rw [interchange,←Finset.sum_sub_distrib]
  unfold original
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have a:=translateThenDouble (labels d) (fun i => row (q i))
  have b:=translateThenDouble (labels d) (fun i => column (q i))
  simp only [dispersion] at a b ⊢
  rw [Finset.sum_add_distrib]
  linear_combination (d.totient : ℤ)*a + (d.totient : ℤ)*b
theorem strictHighReallyPaysNextWholeScore (q : Board) (h : 1195456 < registered q) :
    1195460 ≤ registered q := by rw [genuineCenteredValueIsFourTimesAnInteger] at h ⊢; omega
end OriginalNineGridArithmetic
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset
def Sheet.extra (c:Sheet) (i s:Cell) : Bool :=
 (c.allowedSeats[i.val]?.getD (2^81-1)).testBit s.val
def Sheet.allows (c:Sheet) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else c.frame.open s && c.extra i s
theorem Sheet.permitted (c:Sheet) (q:Board) (hf:c.frame.holds q)
 (hr:∀i,c.extra i (q i)=true) (i:Cell) : c.allows i (q i)=true := by
 by_cases h:i∈c.frame.pinned
 · simp [Sheet.allows,h,hf i h]
 · simp [Sheet.allows,h,c.frame.trueFreeSeat q hf i h,hr]
def Sheet.rowOK (c:Sheet) (i:Cell) : Bool :=
 decide (∀s:Cell,c.allows i s=true → c.salary i s≤c.row i+c.col s)
def Sheet.low (c:Sheet) (d:ℕ) := (c.purse d).floor d (c.rate d)
def Sheet.total (c:Sheet) := ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
theorem Sheet.genuineCap (c:Sheet) (q:Board) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 40, (c.purse d).accept c.frame d (c.rate d)=true) :
 c.scale*original q≤c.total := by
 apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>c.allows i s=true) (c.permitted q held perm) c.row c.col c.low
 · intro i s h
   rw [c.trueSalary i s menu]
   exact of_decide_eq_true (rows i) s h
 · intro d hd
   have interval:=Finset.mem_Icc.mp hd
   have phi : (d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
   have rate : c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
   have nonneg : 0≤c.rate d:=by rw [rate]; positivity
   have p:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonneg held (bills d hd)
   change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
   rw [←mul_assoc,←rate]
   exact p
theorem Sheet.originalBound (c:Sheet) (q:Board) (goal:ℤ) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 40, (c.purse d).accept c.frame d (c.rate d)=true)
 (h:c.total<c.scale*(4*(goal+1))) : original q≤4*goal := by
 have b:=c.genuineCap q pos held perm menu rows bills
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt b h)
 have four : original q=4*OriginalNineGridArithmetic.original q := OriginalNineGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
def mb (m:ℕ) (s:Cell) := m.testBit s.val
def Frame.matches (f:Frame) (m:ℕ) : Prop := ∀s:Cell,f.open s=mb m s
instance Frame.matchDecision (f:Frame) (m:ℕ) : Decidable (f.matches m) := by unfold Frame.matches;infer_instance
def Sheet.quickAllow (c:Sheet) (m:ℕ) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else mb m s && c.extra i s
theorem Sheet.allowCorrect (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i s:Cell) :
 c.allows i s=c.quickAllow m i s := by simp [Sheet.allows,Sheet.quickAllow,ok s]
def Sheet.simpleRow (c:Sheet) (m:ℕ) (i:Cell) : Bool :=
 (List.finRange 81).all fun s=> if c.quickAllow m i s then decide (c.salary i s≤c.row i+c.col s) else true
theorem Sheet.trueRow (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i:Cell) (h:c.simpleRow m i=true) : c.rowOK i=true := by
 apply decide_eq_true;intro s hs
 have allowed:c.quickAllow m i s=true:=(c.allowCorrect m ok i s).symm.trans hs
 have cell:=List.all_eq_true.mp h s (List.mem_finRange s)
 simpa [allowed] using cell
def Tariff.quickAccept (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) : Bool :=
 match p with
 | .two v => decide (v.truth f d ∧
   (∑j∈range v.fixed.size,x (f.pos (v.frozen j)))=v.offX ∧
   (∑j∈range v.fixed.size,y (f.pos (v.frozen j)))=v.offY ∧
   ∀s:Cell,pairSeatRows (mb m) (mb m) rate v.offX v.offY v.floor v.wageA v.wageB s=true)
 | _ => p.accept f d rate
theorem Tariff.quickCorrect (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) (ok:f.matches m) :
 p.accept f d rate=p.quickAccept f m d rate := by
 have ident:f.open=mb m:=funext ok
 cases p <;> try rfl
 simp only [Tariff.accept,Tariff.quickAccept,PairPrices.numerics,ident]
end RealNineGridDual.ReifiedOriginal
end
end

section
open Finset
namespace DelacorteNinePhysical
theorem scorePaysTheRealSalary (q : Board) :
    4 * (physical q : ℤ) = RealNineGridDual.original q := by
  rw [fortyRealDivisors]
  have hx (s : Cell) : X s = RealNineGridDual.x s := by rfl
  have hy (s : Cell) : Y s = RealNineGridDual.y s := by rfl
  have hl (d : ℕ) : donors d = RealNineGridDual.labels d := by rfl
  unfold RealNineGridDual.original RealNineGridDual.moment RealNineGridDual.mass
  change _ = (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ OriginalNineGridArithmetic.labels d then
    (d.totient : ℤ) * ((OriginalNineGridArithmetic.labels d).card : ℤ) else 0) *
    ((RealNineGridDual.x (q i))^2 + (RealNineGridDual.y (q i))^2)) - _
  rw [OriginalNineGridArithmetic.interchange,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have sameLabels : OriginalNineGridArithmetic.labels d=RealNineGridDual.labels d := rfl
  simp only [charge,RealNineGridDual.scatter,hx,hy,hl,sameLabels]
  change (d.totient:ℤ) * (((RealNineGridDual.labels d).card:ℤ) * _ - _ - _) =
    (d.totient:ℤ) * ((RealNineGridDual.labels d).card:ℤ) * _ - (d.totient:ℤ) * (_ + _)
  ring
theorem unflatten (q : Cell ≃ Square) : physical (q.trans finProdFinEquiv) =
   OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := by
  simp [physical, grid]
end DelacorteNinePhysical
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def tile (j k:Fin 9):Cell:=⟨9*j.val+k.val,by omega⟩
def divisor (j:Fin 10)(k:Fin 4):Nat:=4*j.val+k.val+1
def paidOwnerPage (c:Sheet)(m:Nat)(j:Fin 9):Bool:=
 (List.finRange 9).all fun k=>c.simpleRow m (tile j k)
def paidDivisorPage (c:Sheet)(m:Nat)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;(c.purse d).quickAccept c.frame m d (c.rate d)
def allPayments (c:Sheet)(m:Nat):Prop:=
 (∀j:Fin 9,paidOwnerPage c m j=true) ∧ (∀j:Fin 10,paidDivisorPage c m j=true)
theorem everyRelevantBill (c:Sheet)(m:Nat)(seats:c.frame.matches m)
 (all:allPayments c m) (d:Nat)(hd:d∈Icc 1 40):
 (c.purse d).accept c.frame d (c.rate d)=true:=by
 obtain ⟨lo,hi⟩:=mem_Icc.mp hd
 let j:Fin 10:=⟨(d-1)/4,by omega⟩
 let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
 have bills:=all.2 j
 have fine:=List.all_eq_true.mp bills k (List.mem_finRange k)
 have eq:divisor j k=d:=by dsimp [divisor,j,k];omega
 dsimp only at fine
 rw [eq] at fine
 rw [Tariff.quickCorrect _ c.frame m _ _ seats];exact fine
theorem everyRelevantRow (c:Sheet)(m:Nat)(seats:c.frame.matches m)
 (all:allPayments c m) (i:Cell):c.rowOK i=true:=by
 let j:Fin 9:=⟨i.val/9,by omega⟩
 let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have rows:=all.1 j
 have fine:=List.all_eq_true.mp rows k (List.mem_finRange k)
 have eq:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
 exact c.trueRow _ seats _ (eq ▸ fine)
theorem genuineBillForOneDivisor (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q) (seats:c.frame.matches m)(all:allPayments c m)
 (d:Nat)(hd:d∈Icc 1 40):c.low d≤bank c.scale c.pay q d:=by
 have interval:=Finset.mem_Icc.mp hd
 have phi : (d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
 have rate : c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
 have nonneg : 0≤c.rate d:=by rw [rate];positivity
 have p:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonneg held
   (everyRelevantBill c m seats all d hd)
 change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
 rw [←mul_assoc,←rate]
 exact p
theorem singleChairToll (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(i:Cell):
 c.scale*original q + (c.row i+c.col (q i)-c.salary i (q i))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:=Finset.single_le_sum (s:=(Finset.univ:Finset Cell))
  (f:=fun j:Cell=>c.row j+c.col (q j)-c.salary j (q j))
  (fun j _=>positive j) (Finset.mem_univ i)
 rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col] at one
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega
theorem originalBound (c:Sheet)(m:Nat)(goal:ℤ)(all:allPayments c m)
 (seats:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
 (q:Board)(p:c.frame.holds q)(h:∀i,c.extra i (q i)=true):original q≤4*goal:=by
 exact c.originalBound q goal pos p h men (everyRelevantRow c m seats all) (everyRelevantBill c m seats all) low
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
open Finset PublicNineGrid
def frame : Frame := ⟨{29,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,0,0,0,0,0,72,0,0,0,79,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,9,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def donors4 : Donors := ⟨#[3,7,11,15,19,23,27,31,43,51,55,63,67,75],#[35,39,47,59,71,79],#[14,14,14,0,14,14,14,1,14,14,14,2,14,14,14,3,14,14,14,4,14,14,14,5,14,14,14,6,14,14,14,7,14,14,14,14,14,14,14,14,14,14,14,8,14,14,14,14,14,14,14,9,14,14,14,10,14,14,14,14,14,14,14,11,14,14,14,12,14,14,14,14,14,14,14,13,14,14,14,14,14]⟩
def bank4 : Tariff := .axes ⟨donors4,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-110),(-2048),2^60⟩ ⟨donors4,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-114),2048,2^60⟩
def donors5 : Donors := ⟨#[4,9,14,19,24,34,44,49,54,64,69,74],#[29,39,59,79],#[12,12,12,12,0,12,12,12,12,1,12,12,12,12,2,12,12,12,12,3,12,12,12,12,4,12,12,12,12,12,12,12,12,12,5,12,12,12,12,12,12,12,12,12,6,12,12,12,12,7,12,12,12,12,8,12,12,12,12,12,12,12,12,12,9,12,12,12,12,10,12,12,12,12,11,12,12,12,12,12,12]⟩
def bank5 : Tariff := .axes ⟨donors5,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-96),0,2^60⟩ ⟨donors5,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-98),2048,2^60⟩
def donors6 : Donors := ⟨#[5,11,17,23,41,53,65,77],#[29,35,47,59,71],#[8,8,8,8,8,0,8,8,8,8,8,1,8,8,8,8,8,2,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7,8,8,8]⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-58),(-6144),2^60⟩ ⟨donors6,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-56),(-8192),2^60⟩
def donors7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨donors7,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-88),0,2^60⟩ ⟨donors7,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-88),0,2^60⟩
def bank8 : Tariff := .parity
def donors9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072]],(-56),0,2^60⟩ ⟨donors9,true,#[#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072],#[(-6072),(-4554),(-3036),(-1518),0,1518,3036,4554,6072]],(-56),0,2^60⟩
def donors10 : Donors := ⟨#[9,19,49,69],#[29,39,59,79],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,255,2188,14476,9664,14873,10380,12543,15164],#[0,2620,4553,6486,6741,8904,7000,11096,14476],#[0,1933,3866,4121,6284,4380,7000,11096,14476],#[0,3380,158971,390814,16380,12284,136125,12543,14476]],(-32),23664,2^60⟩ ⟨donors10,true,#[#[0,1933,3866,7962,9894,11827,12058,14221,16154],#[0,1933,6028,7961,9894,12057,13990,14221,16154],#[0,1933,4096,6029,7962,8192,12288,14221,16154],#[0,1933,115819,12058,16154,12058,153956,14221,16154]],(-34),34240,2^60⟩
def donors11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-56),0,2^60⟩ ⟨donors11,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-56),0,2^60⟩
def donors12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨donors12,false,#[#[0,16086,34590,8026,8537,20825,82291,24717,41101],#[(-1),4095,3891,16179,20275,20786,16690,24716,28812]],(-16),28812,2^60⟩ ⟨donors12,true,#[#[0,61440,260100,159744,196608,225280,270336,258048,262144],#[0,61440,114688,159744,196608,225280,245760,258048,262144]],(-16),262144,2^60⟩
def donors13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-48),0,2^60⟩ ⟨donors13,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-48),0,2^60⟩
def donors14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624],#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624],#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624],#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624],#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624]],(-40),0,2^60⟩ ⟨donors14,true,#[#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624],#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624],#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624],#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624],#[(-12624),(-9468),(-6312),(-3156),0,3156,6312,9468,12624]],(-40),0,2^60⟩
def donors15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨donors15,false,#[#[0,19011,22732,34624,30924,39116,30924,31299,24661],#[0,45373,12202,72183,123852,75229,30924,57178,23107],#[0,8192,17168,34624,30924,39116,30924,31299,23107]],(-26),62223,2^60⟩ ⟨donors15,true,#[#[0,16679,20400,35020,34506,40794,28592,28967,31105],#[0,9254,14106,64153,116836,66889,26458,21059,20544],#[0,5914,14106,31011,34506,36784,28592,29586,20544]],(-24),55050,2^60⟩
def donors16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,8192,9431,13477,12975,19119,23165,22662,24661],#[0,4047,13684,13477,15476,14973,23165,25164,24661],#[0,7239,23880,13477,15476,14973,33361,28356,24661]],(-22),38138,2^60⟩ ⟨donors16,true,#[#[0,12632,17231,15023,16556,20796,25423,24920,32253],#[0,1533,14165,8364,16556,17231,18764,24920,25595],#[0,2591,19197,8364,16556,17231,23796,25977,25595]],(-24),42150,2^60⟩
def donors17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,2048,5029,6144,9125,10240,13221,15269,17317],#[0,2048,4096,6144,9125,10240,13221,14336,37795],#[0,2048,10240,6144,14729,10240,18432,14336,188807],#[0,9076,46379,7077,9125,11173,47580,22071,17317]],(-32),33701,2^60⟩ ⟨donors17,true,#[#[0,2981,5962,7077,10058,11173,14154,58670,18250],#[0,2981,4096,7077,10058,11173,14154,15269,80080],#[0,2981,35749,7077,10058,11173,43941,15269,189165],#[0,4409,20793,7077,10058,12851,43578,17136,18250]],(-32),36500,2^60⟩
def donors18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨donors18,false,#[#[0,(-1628),(-7772),10660,16804,12115,10819,16963,23107],#[0,6144,12288,10992,6302,24734,30878,24734,23107]],(-16),23106,2^60⟩ ⟨donors18,true,#[#[0,691,(-6000),(-12144),(-18288),(-12080),6352,12496,18640],#[0,6144,24576,30784,36928,30784,24640,18496,18640]],(-16),18640,2^60⟩
def donors19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,8192,4096,12288,11813,16384,12288,20480,20005],#[0,(-4096),4096,3621,9765,7717,12288,11813,31939],#[0,(-475),7717,3621,11813,7717,24101,11813,123336],#[0,(-475),7717,3621,11813,7717,15909,11813,20005]],(-32),27722,2^60⟩ ⟨donors19,true,#[#[0,8192,4096,12288,8336,16384,12288,20480,16528],#[0,(-4096),4096,144,8192,4384,12288,8336,33225],#[0,(-3952),4240,144,16921,4240,20624,8336,16528],#[0,(-3952),4240,144,8336,4240,14476,8336,16528]],(-32),20768,2^60⟩
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
open Finset PublicNineGrid
def bank20 : Tariff := .one ⟨#[39,59,79],(-6),(-10)⟩ 19
def donors21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,31379,68243,108768,105187,115427,76435,43667,24661],#[0,29824,66488,245665,105187,252153,96139,39571,23107],#[0,36864,61520,113140,110672,114595,76435,66051,23107]],(-24),128293,2^60⟩ ⟨donors21,true,#[#[0,39287,76151,111331,108768,117104,84343,51575,33271],#[0,20329,64584,233828,323786,229195,62199,41248,16736],#[0,22752,59616,103520,108768,106255,71968,53600,16736]],(-24),125504,2^60⟩
def donors22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨donors22,false,#[#[0,12583,43303,67879,78119,68275,51495,24871,27429],#[0,34826,88158,49307,59547,62105,115576,43457,8857],#[0,24576,60443,67879,322765,255177,91129,25241,27429]],(-24),86976,2^60⟩ ⟨donors22,true,#[#[0,10240,40960,65536,72345,65536,49152,22528,30554],#[0,41032,100873,62105,72345,63783,111109,41032,27123],#[0,7988,53123,48948,59188,225522,57586,26919,13965]],(-24),86310,2^60⟩
def donors23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨donors23,false,#[#[0,7799,4096,3965,16122,8061,12288,20087,16384],#[0,(-8061),4096,3965,262,8061,12288,4227,259110],#[0,(-8061),26493,3965,14598,8061,34685,4227,16384]],(-24),12288,2^60⟩ ⟨donors23,true,#[#[0,7799,4096,3965,16122,8061,12288,20087,16384],#[0,(-8061),4096,3965,262,8061,12288,4227,264138],#[0,(-8061),10371,3965,14598,8061,18563,4227,163786]],(-24),12288,2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],0,16⟩ 23
def donors25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨donors25,false,#[#[0,15501,41599,24291,36971,24687,44173,15501,139312],#[0,11294,15909,28002,61051,32235,35981,23049,10765],#[0,34423,4233,64780,126220,64780,11755,32235,12152]],(-24),47736,2^60⟩ ⟨donors25,true,#[#[0,727,26824,14536,27217,14536,35016,5747,134587],#[0,12681,15991,26490,27217,30101,26227,21312,14951],#[0,24065,5679,58773,115623,58773,9621,21312,8631]],(-24),35848,2^60⟩
def donors26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨donors26,false,#[#[0,10611,47475,71540,81996,84339,55667,22899,25241],#[0,10611,69432,55156,65766,67955,96849,37529,8857],#[0,22233,150260,71385,496951,71385,168544,22899,25087]],(-24),90853,2^60⟩ ⟨donors26,true,#[#[0,12288,49152,96332,80243,69632,57344,24576,33271],#[0,44617,55667,67955,80243,69632,92383,53248,27123],#[0,5645,145283,54797,410795,319359,140676,24576,13965]],(-24),94208,2^60⟩
def donors27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨donors27,false,#[#[0,29480,58961,77393,80484,85109,69269,44942,29473],#[0,3092,32572,221453,80484,221567,68522,26286,29473],#[0,35374,58961,77393,80484,85109,69269,50837,29473]],(-24),109957,2^60⟩ ⟨donors27,true,#[#[0,41769,71250,79955,83485,86787,81558,57231,37503],#[0,3530,33037,199757,83485,202492,45325,34202,37503],#[0,41769,65355,79955,83485,86787,75663,57231,37503]],(-24),120988,2^60⟩
def donors28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨donors28,false,#[#[0,(-8354),(-37121),(-17688),(-55519),(-18655),(-6367),(-18655),(-6367)],#[0,12288,0,36864,49152,148801,30754,18466,(-6367)]],(-16),(-6367),2^60⟩ ⟨donors28,true,#[#[0,(-12288),(-8449),1051,(-15870),(-3582),(-10833),5551,17839],#[0,16384,28672,21421,33709,156419,26287,30127,17839]],(-16),17838,2^60⟩
def donors29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨donors29,false,#[#[0,73592,922,(-23654),(-16981),(-19558),9114,82706,695989],#[0,73592,102264,139128,128359,143224,110456,82706,409269]],(-16),111378,2^60⟩ ⟨donors29,true,#[#[0,28672,922,(-23654),(-16981),(-19558),9114,82706,111378],#[0,73592,102264,139128,128359,143224,110456,82706,414297]],(-16),111378,2^60⟩
def bank30 : Tariff := .frozen ⟨#[29,59],(-2),0⟩
def donors31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨donors31,false,#[#[0,30720,922,(-25702),(-14933),(-21606),9114,62226,92946],#[0,53112,83832,114552,107879,118648,92024,62226,360117]],(-16),92946,2^60⟩ ⟨donors31,true,#[#[0,30720,922,(-25702),(-14933),(-21606),9114,62226,92946],#[0,53112,83832,114552,107879,118648,92024,62226,365145]],(-16),92946,2^60⟩
def donors32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨donors32,false,#[#[0,(-8237),(-24621),(-24355),(-25340),(-8956),1507,(-8436),580],#[0,9016,(-927),9536,25920,24935,25201,8817,580]],(-16),580,2^60⟩ ⟨donors32,true,#[#[0,3996,(-12388),(-6443),(-22827),(-9536),1441,1528,17912],#[0,16384,16471,27448,40739,24355,30300,13916,17912]],(-16),17912,2^60⟩
def donors33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨donors33,false,#[#[0,(-20480),(-28233),(-69446),(-89926),(-64953),(-20041),439,25241],#[0,20480,65392,264864,110845,90365,69885,41399,20919]],(-16),20919,2^60⟩ ⟨donors33,true,#[#[0,(-20480),(-28233),(-69049),(-89529),(-63276),(-20041),439,31105],#[0,20480,63715,264864,110448,89968,69488,41399,20919]],(-16),20919,2^60⟩
def donors34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨donors34,false,#[#[0,(-16384),(-31835),(-15451),(-27739),(-15054),(-24844),(-8460),7924],#[0,16384,32768,22978,35663,23375,39759,24308,7924]],(-16),7924,2^60⟩ ⟨donors34,true,#[#[0,(-11721),(-26239),(-10520),13515,(-10520),(-19913),(-3529),12855],#[0,16384,32768,23375,6991,23375,39094,24576,12855]],(-16),12855,2^60⟩
def donors35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨donors35,false,#[#[0,(-24576),(-49152),(-122880),(-98304),(-64953),(-40377),(-15945),17632],#[0,24576,49008,82359,106935,467377,106935,33207,8631]],(-16),8631,2^60⟩ ⟨donors35,true,#[#[0,(-24576),(-49152),(-73728),(-147456),(-114249),(-40521),(-15945),27123],#[0,24576,98304,131511,571859,452692,57783,33207,8631]],(-16),8631,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,0⟩
def donors37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨donors37,false,#[#[0,36864,922,12424,(-9711),(-4096),9114,45978,82842],#[0,36864,73728,86938,92553,91034,81920,45978,257853]],(-16),82842,2^60⟩ ⟨donors37,true,#[#[0,36864,0,12424,(-9711),16520,9114,45978,82842],#[0,36864,74650,86938,92553,91034,82842,45978,262881]],(-16),82842,2^60⟩
def donors38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨donors38,false,#[#[0,(-17993),(-36425),(-19747),(-37782),(-15254),(-27795),(-9326),9106],#[0,18469,36901,28456,46888,28853,51603,27099,9106]],(-16),9106,2^60⟩ ⟨donors38,true,#[#[0,(-16312),(-34305),(-15873),(-32628),(-10244),(-26113),(-4168),14264],#[0,21945,40377,28460,46892,30137,48569,30576,14264]],(-16),14264,2^60⟩
def donors39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨donors39,false,#[#[0,(-22233),(-46809),(-77457),(-62607),(-60563),13388,(-1315),25241],#[0,24576,59248,394183,85868,406982,76143,45495,23261]],(-16),23261,2^60⟩ ⟨donors39,true,#[#[0,(-24576),(-49152),(-64659),(-132613),(-58885),(-28233),(-3657),43507],#[0,24576,55228,128956,153532,128956,70071,45495,20919]],(-16),20919,2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,(-2)⟩
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
open Finset PublicNineGrid
def chart : Sheet := ⟨frame,256,#[0,163840,234001,391697,279057,760337,289297,760337,639577,952874,309777,1944223,326161,944053,1281029,1295847,297307,1945795,342545,2098077,1322523,1055544,303502,2810766,831335,1168260,1398245,1962201,221509,9036800,239941,1839802,1281407,922514,1518975,12025856,339507,1066439,1459878,9241600,0,3129667,0,1680850,2252621,621073,0,12091392,289297,1940032,757175,1825963,0,3144807,911889,2818521,829638,735489,0,14712832,0,731393,2257175,1873692,938513,3364691,0,1589804,764433,3852648,0,14123008,0,810411,2390290,1800722,938513,3776044,0,10265600,1398245],#[0,5364705,3740729,2904264,2661061,2914134,3767348,5429131,0,0,3181186,1929711,1289711,1097694,1293807,1946095,3214392,5448945,3742629,1929711,919023,457199,331776,461295,927215,1954287,3787904,2903867,1289711,457199,165888,82944,165888,465391,1301999,2951356,2657480,1097694,331776,82944,0,82944,331776,1106808,2707135,2912456,1293807,461295,165888,82944,165888,469487,1306492,2972347,3771814,1946095,927215,465391,331776,469487,935407,1970671,3851989,5427454,3214392,1954287,1301999,1106808,1306095,1970671,3247599,0,0,5445821,3792370,2945889,2702107,2955759,3818991,0,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4],#[9],#[5,10],#[11],#[4,6,12],#[13],#[7,14],#[5,15],#[4,16],#[17],#[6,9,18],#[19],#[4,5,10,20],#[7,21],#[11,22],#[23],#[4,6,12,24],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,16,32],#[11,33],#[17,34],#[5,7,35],#[],#[37],#[19,38],#[13,39],#[],#[],#[6,7,14,21],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[4,7,14,28],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,16,32],#[5,13],#[6,11,22,33],#[],#[4,17,34],#[23],#[5,7,10,14,35],#[],#[],#[],#[37],#[5,15,25],#[4,19,38],#[7,11],#[6,13,26,39],#[],#[],#[9,27]],#[597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,2361183241434822606848,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,4722366482869645213696,597379360083010119531774,597379360083010119531774,597379360083010119531774,604462909807314587353088,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,1208925819614629174706176,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,1,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,256,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,597379360083010119531774,512,597379360083010119531774]⟩
def freeChairs : Nat := 597379360083010119531774
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset
def D:Finset ℕ:={16,23,25,27,29,32}
theorem indices:D⊆Icc 1 40:=by decide +kernel
def row(s:Cell):ℤ:=(#[0,163840,234001,391697,279057,760337,289297,760337,639577,952873,309777,1944224,326161,944052,1281028,1049990,297307,1945795,342545,2098076,1322522,1055543,(-653409),2810765,351513,1168259,1145177,1962200,(-737001),9036800,239941,1693255,1281406,922513,1518974,12025856,339507,1066438,1459877,9241600,0,3129666,0,1680849,2252621,11025,0,12091392,289297,1839106,757174,1825963,0,3144806,911888,2818520,829638,(-1904),0,14712832,0,731393,2257174,1705622,938512,3364690,0,1589803,261911,3852647,0,14123008,0,810411,2355517,1800721,938512,3776043,0,10265600,1142252] : Array ℤ)[s.val]?.getD 0
def col(s:Cell):ℤ:=(#[0,5364706,3740729,2904265,2661062,2914468,3767348,5429132,0,0,3181186,1929712,1289711,1097694,1293807,1946096,3214393,5448946,3742630,1929712,919023,457199,331776,461295,927224,1954288,3787905,2903868,1289711,457199,165888,82944,165888,465391,1302000,2951357,2657481,1097694,331776,82944,0,82944,331776,1106808,2707136,2912457,1293807,461295,165888,82944,165888,469487,1306493,2972348,3771815,1946096,927215,465391,331776,469487,935407,1970672,3851990,5427455,3214393,1954288,1302000,1106808,1306096,1970672,3247600,0,0,5445822,3792369,2945890,2702107,2955760,3818992,0,0] : Array ℤ)[s.val]?.getD 0
def low(d:ℕ):ℤ:=match d with
 | 23 => -2034814
 | 16 => -354870
 | 25 => -531932
 | 27 => -278098
 | 29 => -1473147
 | 32 => -105033
 | _ => 0
theorem allPrintedOwners:(∑i,row i)=158468396:=by decide +kernel
theorem allPhysicalChairs:(∑s,col s)=144567820:=by decide +kernel
theorem exactFloors:(∑d∈Icc 1 40,if d∈D then low d else chart.low d)= -3000032:=by decide +kernel
theorem exactIntegerSlack:256*(4*298864)-(((∑i,row i)+∑s,col s)-∑d∈Icc 1 40,if d∈D then low d else chart.low d)=488:=by rw [allPrintedOwners,allPhysicalChairs,exactFloors];norm_num
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.NamedBankUpdates
open Finset
def patch (c : Sheet) (D : Finset ℕ) (u : Wage) : Wage :=
  fun d => if d ∈ D then u d else c.pay d
/-- The nonedited invoices retain their own original coordinate/domain proof,
with no hypothesis whatsoever on any old row price or edited bank. -/
theorem unchanged (c : Sheet) (D : Finset ℕ) (u : Wage) (q : Board) (d : ℕ)
    (range : d ∈ Icc 1 40) (untouched : d ∉ D) (pos : 0 < c.scale)
    (held : c.frame.holds q)
    (legal : (c.purse d).accept c.frame d (c.rate d) = true) :
    c.low d ≤ bank c.scale (patch c D u) q d := by
  obtain ⟨leD,hiD⟩ := mem_Icc.mp range
  have phi : (d.totient : ℤ) = fastPhi d := trueTotients ⟨d, by omega⟩
  have rate : c.rate d = c.scale*(d.totient:ℤ) := by simp [Sheet.rate,phi]
  have nn : 0≤c.rate d := by rw [rate]; positivity
  have paid := (c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nn held legal
  simp only [bank, patch, if_neg untouched]
  change c.low d ≤ c.scale*((d.totient:ℤ)*physicalSquare d q) + ∑i, c.pay d i (q i)
  rw [←mul_assoc, ←rate]
  exact paid
/-- Only the amended divisor row payments need to be added to the old exact
salary, not all forty physical scatter terms. -/
theorem amendedSalary (c : Sheet) (D : Finset ℕ) (u : Wage) (i s : Cell)
    (range : D ⊆ Icc 1 40) (menu : decide c.exactMenu = true) :
    prize c.scale (patch c D u) i s = c.salary i s + ∑d ∈ D, (u d i s - c.pay d i s) := by
  rw [←c.trueSalary i s menu]
  have delta (d : ℕ) : patch c D u d i s =
      c.pay d i s + (if d ∈ D then u d i s - c.pay d i s else 0) := by
    by_cases h : d ∈ D <;> simp [patch,h]
  have restricted : (∑d ∈ Icc 1 40, (if d ∈ D then u d i s - c.pay d i s else 0)) =
      ∑d ∈ D, (u d i s - c.pay d i s) := by
    calc
      _ = ∑d ∈ D, (if d ∈ D then u d i s - c.pay d i s else 0) :=
        (sum_subset range (fun d _ hn => by simp [hn])).symm
      _ = _ := sum_congr rfl fun d hd => by simp [hd]
  simp only [prize, delta, sum_add_distrib,restricted]
  abel
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.NamedBankUpdates
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.NamedBankUpdates
open Finset
def patchedFloor (c:Sheet) (D:Finset ℕ) (replacement:ℕ→ℤ) (d:ℕ) : ℤ :=
  if d∈D then replacement d else c.low d
theorem board (c:Sheet) (D:Finset ℕ) (u:Wage) (replacement:ℕ→ℤ)
    (rows cols:Cell→ℤ) (q:Board) (range:D⊆Icc 1 40) (pos:0<c.scale)
    (held:c.frame.holds q) (allowed:∀i,c.extra i (q i)=true)
    (menu:decide c.exactMenu=true)
    (pen:∀i s, c.allows i s=true →
      c.salary i s + ∑d∈D,(u d i s-c.pay d i s) ≤ rows i + cols s)
    (old:∀d∈Icc 1 40, d∉D → (c.purse d).accept c.frame d (c.rate d)=true)
    (new:∀d∈D, replacement d ≤ bank c.scale (fun _=>u d) q d) :
    c.scale * original q ≤ ((∑i,rows i)+∑s,cols s)-∑d∈Icc 1 40,patchedFloor c D replacement d := by
  apply wholeOriginalBoardCeiling q c.scale (patch c D u) (fun i s=>c.allows i s=true)
    (c.permitted q held allowed) rows cols (patchedFloor c D replacement)
  · intro i s h
    rw [amendedSalary c D u i s range menu]
    exact pen i s h
  · intro d hd
    by_cases h:d∈D
    · simpa only [patchedFloor,patch,bank,if_pos h] using new d h
    · simpa only [patchedFloor,if_neg h] using unchanged c D u q d hd h pos held (old d hd h)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.NamedBankUpdates
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
def change23owner23(s:Cell):ℤ:=(#[0,7799,(-433117),(-636821),(-691399),(-627612),(-415565),46299,0,0,(-559149),(-804351),(-909032),(-933900),(-904418),(-793234),(-537586),57060,(-432018),(-804348),(-938620),(-951006),(-929275),(-947730),(-930409),(-785898),(-401055),(-636872),(-908904),(-951020),(-865517),(-820463),(-863411),(-942808),(-894973),(-602390),(-693205),(-933755),(-929130),(-820461),(-790031),(-818355),(-924979),(-922483),(-660431),(-628632),(-904419),(-947730),(-863461),(-818405),(-862545),(-939913),(-892249),(-590293),(-413481),(-793381),(-930514),(-942812),(-925025),(-939931),(-922229),(-774806),(-364148),45457,(-537590),(-785854),(-894907),(-922552),(-892508),(-774807),(-516038),0,0,55498,(-398905),(-605054),(-662946),(-598635),(-381547),0,0]:Array ℤ)[s.val]?.getD 0
def change23owner46(s:Cell):ℤ:=(#[0,(-8061),(-343510),(-470293),(-505544),(-463455),(-326293),30096,0,0,(-437080),(-575329),(-614246),(-622361),(-610053),(-562290),(-414314),41648,(-342553),(-575184),(-603988),(-543174),(-519027),(-538747),(-595780),(-556753),(-313399),(-470482),(-614152),(-543027),(-403631),(-345142),(-401993),(-534632),(-601865),(-439136),(-507481),(-622361),(-519019),(-345142),(-299825),(-342889),(-514419),(-612443),(-474227),(-464473),(-610054),(-538739),(-401990),(-342833),(-401145),(-530743),(-597463),(-426602),(-324063),(-562300),(-595797),(-534595),(-514359),(-530744),(-588390),(-543998),(-276538),29259,(-414338),(-556760),(-601865),(-612445),(-597759),(-544044),(-393528),0,0,40083,(-311297),(-441826),(-476674),(-434890),(-293881),0,0]:Array ℤ)[s.val]?.getD 0
def change23owner69(s:Cell):ℤ:=(#[0,(-8061),(-298146),(-412933),(-441032),(-406111),(-280929),30113,0,0,(-380775),(-489314),(-506727),(-495752),(-502526),(-476267),(-358570),41655,(-297186),(-489168),(-472607),(-399815),(-368492),(-395380),(-464400),(-470721),(-268022),(-413122),(-506632),(-399667),(-229244),(-173094),(-227606),(-391274),(-494329),(-381794),(-442970),(-495752),(-368483),(-173094),(-113279),(-170859),(-364583),(-485854),(-409798),(-407130),(-502527),(-395372),(-227600),(-170803),(-226745),(-387376),(-489945),(-369251),(-278697),(-476276),(-464414),(-391236),(-364584),(-387376),(-456997),(-457983),(-231161),29275,(-358499),(-470728),(-494329),(-485855),(-490240),(-458030),(-336937),0,0,40091,(-265921),(-384483),(-412266),(-377539),(-248505),0,0]:Array ℤ)[s.val]?.getD 0
def toll23(i s:Cell):ℤ:=(if i=22 then change23owner23 s else 0)+(if i=45 then change23owner46 s else 0)+(if i=68 then change23owner69 s else 0)
def change16owner16(s:Cell):ℤ:=(#[0,12632,(-186315),(-233306),(-229300),(-231244),(-172525),44061,0,0,(-216904),(-226519),(-173768),(-144168),(-173430),(-214389),(-198022),58582,(-182979),(-225644),(-111831),27486,87972,30346,(-103791),(-208043),(-151777),(-232132),(-172396),27978,255078,336804,254062,36709,(-164546),(-204281),(-232881),(-149654),87419,334784,415959,335674,90647,(-139420),(-199928),(-228746),(-171255),30392,255936,333202,254354,36031,(-162756),(-194195),(-166171),(-212215),(-106994),32887,86059,36031,(-98112),(-197770),(-120627),42001,(-197715),(-209801),(-162697),(-142020),(-165639),(-202561),(-181386),0,0,57328,(-155038),(-207499),(-206299),(-204500),(-139988),0,0]:Array ℤ)[s.val]?.getD 0
def change16owner32(s:Cell):ℤ:=(#[0,1533,(-85376),(-85612),(-61725),(-75645),(-74705),28333,0,0,(-89115),(-24055),49677,92998,52725,(-17679),(-65308),32888,(-76996),(-23763),129654,269856,338150,274933,134644,(-3447),(-55827),(-77161),53749,275098,478088,561866,482357,277072,64103,(-58014),(-61643),87226,330605,553335,634478,553760,331841,97782,(-41159),(-77935),48824,269578,469650,553635,475626,270806,64349,(-52340),(-69743),(-20636),123491,266430,327696,273380,131459,(-652),(-35903),28259,(-66560),(-9865),61190,96697,66481,684,(-42824),0,0,35272,(-57030),(-62406),(-38943),(-53175),(-44556),0,0]:Array ℤ)[s.val]?.getD 0
def change16owner64(s:Cell):ℤ:=(#[0,2591,(-86397),(-88254),(-73793),(-79165),(-74689),34610,0,0,(-89907),(-27243),46053,81089,49850,(-16949),(-66228),41490,(-74236),(-25468),125581,273738,333747,277034,135445,(-4916),(-54222),(-79471),55444,279725,494106,577396,495232,283008,59757,(-61149),(-67834),82993,332415,575104,668379,573407,334881,89908,(-46962),(-81372),48933,272985,486593,572386,493272,278354,60173,(-54761),(-69172),(-16769),125902,277678,329893,282412,138812,(-707),(-34203),30754,(-68000),(-13574),58415,85106,63857,1029,(-44590),0,0,42277,(-57218),(-64894),(-49337),(-55688),(-44018),0,0]:Array ℤ)[s.val]?.getD 0
def toll16(i s:Cell):ℤ:=(if i=15 then change16owner16 s else 0)+(if i=31 then change16owner32 s else 0)+(if i=63 then change16owner64 s else 0)
def change25owner25(s:Cell):ℤ:=(#[0,727,(-277245),(-379924),(-396669),(-366538),(-263953),30875,0,0,(-349945),(-445375),(-461512),(-443344),(-457165),(-436684),(-334918),41469,(-274512),(-441667),(-418393),(-334570),(-301387),(-332372),(-414753),(-430955),(-254906),(-370050),(-456095),(-334570),(-156129),(-101707),(-155979),(-332372),(-453483),(-349716),(-387714),(-437928),(-301644),(-103019),(-37171),(-101938),(-303666),(-437750),(-365758),(-366874),(-456095),(-333683),(-157291),(-101938),(-156210),(-330555),(-450710),(-340986),(-263339),(-443259),(-421178),(-333683),(-302995),(-330555),(-411903),(-424285),(-222878),22838,(-341103),(-437140),(-453683),(-437103),(-453375),(-426753),(-321885),0,0,38994,(-251124),(-350269),(-367609),(-345831),(-240359),0,0]:Array ℤ)[s.val]?.getD 0
def change25owner50(s:Cell):ℤ:=(#[0,12681,(-91025),(-75535),(-58138),(-73391),(-84276),45745,0,0,(-98416),2110,115831,152088,117422,4782,(-90618),48973,(-88101),4506,197905,399179,475126,401815,196726,9385,(-76572),(-72923),119066,401553,688084,778377,686299,400367,117801,(-60414),(-58554),154803,478559,780685,868806,776095,468640,149684,(-47833),(-70489),121204,403826,687894,777984,685911,401030,116713,(-52131),(-78855),9302,198741,399600,469863,403546,197723,10756,(-47704),45681,(-89370),8188,115766,150785,117385,10886,(-82846),0,0,53139,(-74641),(-64251),(-52010),(-63508),(-68835),0,0]:Array ℤ)[s.val]?.getD 0
def change25owner75(s:Cell):ℤ:=(#[0,24065,(-29510),10844,49798,10885,(-26849),47322,0,0,(-1360),139342,274324,328130,272158,137130,481,53847,(-32331),137132,385156,615121,712966,612234,380732,137540,(-21906),11086,274722,615598,922964,1029145,919025,612071,268497,20129,51756,331361,717040,1034343,1135776,1030954,709418,321837,62172,10795,276174,614796,922476,1029280,920762,609825,268066,26330,(-25663),135887,381325,611379,705128,608493,379264,135436,4398,45746,(-529),138188,269577,319836,266617,136662,1281,0,0,52932,(-17794),17820,56485,17820,(-16806),0,0]:Array ℤ)[s.val]?.getD 0
def toll25(i s:Cell):ℤ:=(if i=24 then change25owner25 s else 0)+(if i=49 then change25owner50 s else 0)+(if i=74 then change25owner75 s else 0)
def change27owner27(s:Cell):ℤ:=(#[0,41769,(-136583),(-173112),(-172191),(-173056),(-119240),79597,0,0,(-174458),(-166559),(-104855),(-77605),(-113939),(-158710),(-156616),86791,(-136641),(-171455),(-54080),99812,169973,103952,(-46304),(-163469),(-110413),(-174029),(-109751),91272,323583,414620,337954,105533,(-99418),(-145834),(-172582),(-80401),161434,414984,493769,416712,171599,(-64141),(-135072),(-176460),(-116735),99131,333133,419282,337254,109674,(-85446),(-124607),(-126506),(-168636),(-51131),104588,170654,108314,(-40588),(-136580),(-67157),69260,(-165166),(-154212),(-98651),(-67301),(-87002),(-137939),(-135245),0,0,83623,(-102096),(-143632),(-140642),(-136798),(-88405),0,0]:Array ℤ)[s.val]?.getD 0
def change27owner54(s:Cell):ℤ:=(#[0,3530,33569,127414,180136,141429,59471,34208,0,0,105770,321421,513499,581765,519831,335522,116458,40330,50902,334979,672611,950249,1052780,949994,674437,334386,57573,138736,521905,948625,1318287,1447933,1313032,952978,522013,152860,190381,597061,1061775,1445881,1579254,1447404,1059462,595354,203148,141872,522839,947631,1306989,1435805,1316423,956038,522918,161095,55198,330523,663025,935681,1041462,948925,674508,340516,87160,24448,106993,321807,508176,577712,517044,336660,133149,0,0,33011,51789,139098,188246,144006,66470,0,0]:Array ℤ)[s.val]?.getD 0
def change27owner81(s:Cell):ℤ:=(#[0,41769,(-139509),(-176037),(-174933),(-176760),(-117995),80842,0,0,(-174457),(-169485),(-107780),(-80530),(-116865),(-157745),(-155651),86792,(-138837),(-173651),(-54079),96886,167048,101698,(-48558),(-165998),(-112981),(-176819),(-112541),89193,321503,411694,335699,102740,(-102227),(-148758),(-175508),(-83250),158760,412310,488945,414458,168805,(-66950),(-137996),(-181840),(-119585),96340,330342,414231,331875,107551,(-87569),(-126745),(-126302),(-168548),(-53922),100782,166848,104373,(-42711),(-138702),(-69295),69464,(-163912),(-157624),(-102063),(-70091),(-90943),(-141880),(-138452),0,0,85365,(-105020),(-146556),(-143712),(-139723),(-91330),0,0]:Array ℤ)[s.val]?.getD 0
def toll27(i s:Cell):ℤ:=(if i=26 then change27owner27 s else 0)+(if i=53 then change27owner54 s else 0)+(if i=80 then change27owner81 s else 0)
def change29owner29(s:Cell):ℤ:=(#[0,28672,(-409558),(-603024),(-646765),(-595485),(-393687),66517,0,0,(-546992),(-807674),(-904957),(-923105),(-900346),(-795898),(-526805),78984,(-408703),(-807674),(-947961),(-982778),(-969680),(-977146),(-940275),(-791802),(-380639),(-603028),(-905054),(-982778),(-932338),(-923634),(-928754),(-975098),(-893690),(-574355),(-648555),(-923105),(-969680),(-923634),(-936946),(-922610),(-966377),(-915245),(-620425),(-596365),(-900346),(-977153),(-928761),(-922610),(-924658),(-968954),(-888883),(-561300),(-391454),(-795905),(-940288),(-975105),(-966377),(-968954),(-932089),(-779514),(-345395),65679,(-526812),(-791809),(-893690),(-914922),(-889079),(-779514),(-506106),0,0,77422,(-378616),(-577089),(-622940),(-569594),(-362746),0,0]:Array ℤ)[s.val]?.getD 0
def change29owner58(s:Cell):ℤ:=(#[0,73592,(-263772),(-395798),(-413854),(-388516),(-248158),109905,0,0,(-340791),(-494977),(-528769),(-535442),(-523646),(-483709),(-320089),119812,(-262918),(-494977),(-532865),(-477569),(-450945),(-472446),(-524664),(-478589),(-234342),(-395803),(-528769),(-477569),(-365689),(-317825),(-361589),(-469374),(-518525),(-366618),(-415483),(-535442),(-450945),(-317825),(-290045),(-316174),(-449294),(-529234),(-386725),(-389396),(-523649),(-472449),(-361593),(-316174),(-358777),(-464513),(-513466),(-353769),(-245925),(-483713),(-524673),(-469377),(-449294),(-464513),(-517761),(-467585),(-199304),109061,(-320096),(-478593),(-518529),(-528910),(-513662),(-467585),(-299649),0,0,118243,(-232319),(-369352),(-389240),(-362111),(-216703),0,0]:Array ℤ)[s.val]?.getD 0
def toll29(i s:Cell):ℤ:=(if i=28 then change29owner29 s else 0)+(if i=57 then change29owner58 s else 0)
def change32owner32(s:Cell):ℤ:=(#[0,3996,(-63216),(-59338),(-61009),(-62872),(-54735),16542,0,0,(-56839),(-25443),34957,49161,31954,(-24659),(-59742),20789,(-74189),(-25589),82022,183962,216906,182057,78075,(-31061),(-59545),(-71036),25355,178809,327919,362167,324370,179670,28119,(-57408),(-64334),50554,219185,367236,383865,365856,221534,50751,(-50878),(-62950),33561,188338,334326,361338,326786,187154,33558,(-46434),(-53362),(-21559),84577,184923,218044,182737,79276,(-17445),(-29573),17362,(-58184),(-26920),29799,46055,25577,(-25547),(-60910),0,0,18967,(-57941),(-57722),(-60063),(-61030),(-50031),0,0]:Array ℤ)[s.val]?.getD 0
def change32owner64(s:Cell):ℤ:=(#[0,16384,(-50501),(-44003),(-34566),(-46985),(-43188),25080,0,0,(-43527),(-10933),50783,75525,47230,(-13347),(-46271),29499,(-65620),(-11820),96975,193964,239517,191645,90686,(-17315),(-49318),(-55600),38789,185562,330495,370620,328571,190289,44891,(-41241),(-43929),69980,235590,367174,375140,372702,236989,71664,(-31001),(-47207),47532,195740,334961,371550,326837,196659,48925,(-31945),(-42911),(-12658),96230,192915,237821,188781,88324,(-7321),(-20327),26949,(-44606),(-12207),45523,72726,41038,(-13676),(-47303),0,0,28323,(-45111),(-42141),(-33991),(-45624),(-38256),0,0]:Array ℤ)[s.val]?.getD 0
def toll32(i s:Cell):ℤ:=(if i=31 then change32owner32 s else 0)+(if i=63 then change32owner64 s else 0)
def u:Wage:=fun d=>match d with
 | 23 => toll23
 | 16 => toll16
 | 25 => toll25
 | 27 => toll27
 | 29 => toll29
 | 32 => toll32
 | _ => fun _ _=>0
def cash(i s:Cell):ℤ:=chart.salary i s+∑d∈D,(u d i s-chart.pay d i s)
def line(i:Cell):Bool:=(List.finRange 81).all fun s=>decide (chart.quickAllow freeChairs i s=true → cash i s ≤ row i+col s)
theorem trueLine(i s:Cell)(seats:chart.frame.matches freeChairs)(paid:line i=true)(legal:chart.allows i s=true):cash i s≤row i+col s:=by
 apply of_decide_eq_true (List.all_eq_true.mp paid s (List.mem_finRange s))
 rw [←chart.allowCorrect freeChairs seats i s]
 exact legal
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
def changed:Finset Cell:={15,22,24,26,28,31,45,49,53,57,63,68,74,80}
theorem exactly14:changed.card=14:=by decide +kernel
def protectedRow(i:Cell):ℤ:=if i∈changed then row i else max (row i) (chart.row i)
def protectedCol(s:Cell):ℤ:=max (col s) (chart.col s)
theorem protectedOwnerTotal:(∑i,protectedRow i)=158468423:=by decide +kernel
theorem protectedChairTotal:(∑s,protectedCol s)=144567821:=by decide +kernel
theorem marginRetained:256*(4*298864)-(((∑i,protectedRow i)+∑s,protectedCol s)-∑d∈Icc 1 40,if d∈D then low d else chart.low d)=460:=by rw [protectedOwnerTotal,protectedChairTotal,exactFloors];norm_num
theorem allFormerlyZero:∀i:Cell,i∉changed→∀k:Fin 41,k.val∈D→(chart.purse k.val).pays i=false:=by decide +kernel
theorem allNowZero(i s:Cell)(hi:i∉changed)(d:ℕ)(hd:d∈D):u d i s=0:=by
 have n15:i≠15:=fun eq=>hi (eq ▸ (by decide +kernel : (15:Cell)∈changed))
 have n22:i≠22:=fun eq=>hi (eq ▸ (by decide +kernel : (22:Cell)∈changed))
 have n24:i≠24:=fun eq=>hi (eq ▸ (by decide +kernel : (24:Cell)∈changed))
 have n26:i≠26:=fun eq=>hi (eq ▸ (by decide +kernel : (26:Cell)∈changed))
 have n28:i≠28:=fun eq=>hi (eq ▸ (by decide +kernel : (28:Cell)∈changed))
 have n31:i≠31:=fun eq=>hi (eq ▸ (by decide +kernel : (31:Cell)∈changed))
 have n45:i≠45:=fun eq=>hi (eq ▸ (by decide +kernel : (45:Cell)∈changed))
 have n49:i≠49:=fun eq=>hi (eq ▸ (by decide +kernel : (49:Cell)∈changed))
 have n53:i≠53:=fun eq=>hi (eq ▸ (by decide +kernel : (53:Cell)∈changed))
 have n57:i≠57:=fun eq=>hi (eq ▸ (by decide +kernel : (57:Cell)∈changed))
 have n63:i≠63:=fun eq=>hi (eq ▸ (by decide +kernel : (63:Cell)∈changed))
 have n68:i≠68:=fun eq=>hi (eq ▸ (by decide +kernel : (68:Cell)∈changed))
 have n74:i≠74:=fun eq=>hi (eq ▸ (by decide +kernel : (74:Cell)∈changed))
 have n80:i≠80:=fun eq=>hi (eq ▸ (by decide +kernel : (80:Cell)∈changed))
 simp only [D,mem_insert,mem_singleton] at hd
 rcases hd with hd|hd|hd|hd|hd|hd
 all_goals subst d
 all_goals simp only [u,toll16,toll23,toll25,toll27,toll29,toll32,if_neg n15,if_neg n22,if_neg n24,if_neg n26,if_neg n28,if_neg n31,if_neg n45,if_neg n49,if_neg n53,if_neg n57,if_neg n63,if_neg n68,if_neg n74,if_neg n80,add_zero]
theorem untouchedSalary(i s:Cell)(hi:i∉changed):cash i s=chart.salary i s:=by
 unfold cash
 have allZero:∀d∈D,u d i s-chart.pay d i s=0:=by
  intro d hd
  obtain ⟨_,upper⟩:=mem_Icc.mp (indices hd)
  have t:=(chart.purse d).nothingFromOtherTiles (chart.rate d) i s (allFormerlyZero i hi ⟨d,by omega⟩ hd)
  change chart.pay d i s=0 at t
  rw [allNowZero i s hi d hd,t,sub_zero]
 rw [sum_eq_zero allZero,add_zero]
theorem protectedSalaries(i s:Cell)(paid:chart.allows i s=true)(old:i∉changed→chart.rowOK i=true)(special:i∈changed→cash i s≤row i+col s):cash i s≤protectedRow i+protectedCol s:=by
 by_cases active:i∈changed
 · simp only [protectedRow,if_pos active,protectedCol];exact (special active).trans (add_le_add_right (le_max_left _ _) _)
 · rw [untouchedSalary i s active]
   exact (of_decide_eq_true (old active) s paid).trans (add_le_add (by simp [protectedRow,active]) (le_max_right _ _))
def hybrid(i:Cell):Bool:=if i∈changed then line i else chart.simpleRow freeChairs i
theorem hybridCorrect(i s:Cell)(seats:chart.frame.matches freeChairs)(invoice:hybrid i=true)(legal:chart.allows i s=true):cash i s≤protectedRow i+protectedCol s:=by
 apply protectedSalaries i s legal
 · intro h
   exact chart.trueRow freeChairs seats i (by simpa only [hybrid,if_neg h] using invoice)
 · intro h
   apply trueLine i s seats _ legal
   simpa only [hybrid,if_pos h] using invoice
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ActualStrictFirstSevenPins
structure Holds (q:Board):Prop where
 p60:q 59=0
 p72:q 71=8
 p80:q 79=9
 p30:q 29=71
 p36:q 35=72
 p40:q 39=79
 p48:q 47=80
def owners:Finset Cell:={59,71,79,29,35,39,47}
def free(s:Cell):Bool:=s.val != 0 && s.val != 8 && s.val != 9 && s.val != 71 && s.val != 72 && s.val != 79 && s.val != 80
theorem notOnFixedChairs(q:Board)(h:Holds q)(i:Cell)(hi:i∉owners):free (q i)=true:=by
 have diff (j k:Cell)(hk:q j=k)(hj:j∈owners): (q i).val≠k.val:=by
  intro bad
  have qi:q i=q j:=(Fin.ext bad).trans hk.symm
  exact hi ((q.injective qi).symm ▸ hj)
 have n0:(q i).val ≠ 0:=diff 59 0 h.p60 (by decide +kernel)
 have n8:(q i).val ≠ 8:=diff 71 8 h.p72 (by decide +kernel)
 have n9:(q i).val ≠ 9:=diff 79 9 h.p80 (by decide +kernel)
 have n71:(q i).val ≠ 71:=diff 29 71 h.p30 (by decide +kernel)
 have n72:(q i).val ≠ 72:=diff 35 72 h.p36 (by decide +kernel)
 have n79:(q i).val ≠ 79:=diff 39 79 h.p40 (by decide +kernel)
 have n80:(q i).val ≠ 80:=diff 47 80 h.p48 (by decide +kernel)
 simp [free,n0,n8,n9,n71,n72,n79,n80]
end RealNineGridDual.ActualStrictFirstSevenPins
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset ActualStrictFirstSevenPins
theorem pinnedAreTheSeven:chart.frame.pinned=owners:=by decide +kernel
theorem correctFree:∀s:Cell,mb freeChairs s=free s:=by decide +kernel
theorem otherMasks:∀i:Cell,i∉owners→chart.allowedSeats[i.val]?.getD (2^81-1)=freeChairs:=by decide +kernel
theorem maskAtPin:∀i∈chart.frame.pinned,chart.extra i (chart.frame.pos i)=true:=by decide +kernel
theorem physicalFreeDomain:chart.frame.matches freeChairs:=by decide +kernel
theorem held(q:Board)(h:Holds q):chart.frame.holds q:=by
 intro i hi
 rw [pinnedAreTheSeven] at hi
 simp only [owners,mem_insert,mem_singleton] at hi
 rcases hi with h1|h1|h1|h1|h1|h1|h1
 · subst i;exact h.p60.trans (by decide +kernel)
 · subst i;exact h.p72.trans (by decide +kernel)
 · subst i;exact h.p80.trans (by decide +kernel)
 · subst i;exact h.p30.trans (by decide +kernel)
 · subst i;exact h.p36.trans (by decide +kernel)
 · subst i;exact h.p40.trans (by decide +kernel)
 · subst i;exact h.p48.trans (by decide +kernel)
theorem extras(q:Board)(h:Holds q):∀i,chart.extra i (q i)=true:=by
 intro i
 by_cases hi:i∈chart.frame.pinned
 · rw [held q h i hi];exact maskAtPin i hi
 · have outside:i∉owners:=by rwa [←pinnedAreTheSeven]
   unfold Sheet.extra
   rw [otherMasks i outside]
   exact (correctFree (q i)).trans (notOnFixedChairs q h i outside)
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ScalarTripleSweep
abbrev Axis:=Fin 9
abbrev SumAxis:=Fin 17
def row(s:Cell):Axis:=⟨s.val/9,by omega⟩
def col(s:Cell):Axis:=⟨s.val%9,by omega⟩
def plus(a b:Axis):SumAxis:=⟨a.val+b.val,by omega⟩
def single(t:Axis):ℤ:=2*(t.val:ℤ)-8
def both(t:SumAxis):ℤ:=2*(t.val:ℤ)-16
theorem linear(a b:Axis):both (plus a b)=single a+single b:=by simp [both,plus,single];ring
structure Book where
 g:ℤ
 ox:ℤ
 oy:ℤ
 lo:ℤ
 aa:Cell→ℤ
 bb:Cell→ℤ
 cc:Cell→ℤ
 P:SumAxis→SumAxis→ℤ
 H:SumAxis→Axis→ℤ
def trueValue(B:Book)(a b c:Cell):ℤ:=B.g*((B.ox+x a+x b+x c)^2+(B.oy+y a+y b+y c)^2)+B.aa a+B.bb b+B.cc c
/-- No distinctness, spatial order, minimized matching, or coordination
between the three donors is required. Each relaxation is a lower bound. -/
theorem one(B:Book)(a b c:Cell)
 (ab:B.P (plus (row a) (row b)) (plus (col a) (col b)) ≤ B.aa a+B.bb b)
 (xc:B.H (plus (row a) (row b)) (col c) ≤ B.cc c+B.g*(B.ox+both (plus (row a) (row b))+x c)^2)
 (last:B.lo ≤ B.P (plus (row a) (row b)) (plus (col a) (col b))+B.H (plus (row a) (row b)) (col c)+B.g*(B.oy+both (plus (col a) (col b))+single (col c))^2):
 B.lo≤trueValue B a b c:=by
 rw [linear] at xc last
 change B.H (plus (row a) (row b)) (col c)≤B.cc c+B.g*(B.ox+(x a+x b)+x c)^2 at xc
 change B.lo≤B.P (plus (row a) (row b)) (plus (col a) (col b))+B.H (plus (row a) (row b)) (col c)+B.g*(B.oy+(y a+y b)+y c)^2 at last
 unfold trueValue
 rw [mul_add]
 simp only [←add_assoc] at xc last
 omega
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor16
def allowed (s:Cell):Bool:=s.val != 0 && s.val != 8 && s.val != 9 && s.val != 71 && s.val != 72 && s.val != 79 && s.val != 80
def atI (t:Array ℤ)(s:ℕ):ℤ:=t[s]?.getD 0
def fee0(s:Cell):ℤ:=atI #[0,12632,(-186315),(-233306),(-229300),(-231244),(-172525),44061,0,0,(-216904),(-226519),(-173768),(-144168),(-173430),(-214389),(-198022),58582,(-182979),(-225644),(-111831),27486,87972,30346,(-103791),(-208043),(-151777),(-232132),(-172396),27978,255078,336804,254062,36709,(-164546),(-204281),(-232881),(-149654),87419,334784,415959,335674,90647,(-139420),(-199928),(-228746),(-171255),30392,255936,333202,254354,36031,(-162756),(-194195),(-166171),(-212215),(-106994),32887,86059,36031,(-98112),(-197770),(-120627),42001,(-197715),(-209801),(-162697),(-142020),(-165639),(-202561),(-181386),0,0,57328,(-155038),(-207499),(-206299),(-204500),(-139988),0,0] s.val
def fee1(s:Cell):ℤ:=atI #[0,1533,(-85376),(-85612),(-61725),(-75645),(-74705),28333,0,0,(-89115),(-24055),49677,92998,52725,(-17679),(-65308),32888,(-76996),(-23763),129654,269856,338150,274933,134644,(-3447),(-55827),(-77161),53749,275098,478088,561866,482357,277072,64103,(-58014),(-61643),87226,330605,553335,634478,553760,331841,97782,(-41159),(-77935),48824,269578,469650,553635,475626,270806,64349,(-52340),(-69743),(-20636),123491,266430,327696,273380,131459,(-652),(-35903),28259,(-66560),(-9865),61190,96697,66481,684,(-42824),0,0,35272,(-57030),(-62406),(-38943),(-53175),(-44556),0,0] s.val
def fee2(s:Cell):ℤ:=atI #[0,2591,(-86397),(-88254),(-73793),(-79165),(-74689),34610,0,0,(-89907),(-27243),46053,81089,49850,(-16949),(-66228),41490,(-74236),(-25468),125581,273738,333747,277034,135445,(-4916),(-54222),(-79471),55444,279725,494106,577396,495232,283008,59757,(-61149),(-67834),82993,332415,575104,668379,573407,334881,89908,(-46962),(-81372),48933,272985,486593,572386,493272,278354,60173,(-54761),(-69172),(-16769),125902,277678,329893,282412,138812,(-707),(-34203),30754,(-68000),(-13574),58415,85106,63857,1029,(-44590),0,0,42277,(-57218),(-64894),(-49337),(-55688),(-44018),0,0] s.val
def pair(s t:SumAxis):ℤ:=atI #[1000000000,1000000000,14165,(-184782),(-271691),(-318682),(-318918),(-316620),(-316856),(-308011),(-306889),(-305949),(-247230),(-144192),72394,1000000000,1000000000,1000000000,1000000000,(-215371),(-302280),(-322421),(-318415),(-320359),(-302164),(-301224),(-300001),(-298614),(-294608),(-296552),(-272727),(-169689),76949,1000000000,1000000000,(-181446),(-306019),(-315634),(-311256),(-308240),(-301289),(-303504),(-287137),(-293419),(-293655),(-289133),(-285127),(-287071),(-263330),(-165134),91470,1000000000,(-293900),(-317508),(-317744),(-306461),(-308405),(-306837),(-275018),(-297158),(-272731),(-289657),(-291320),(-287314),(-289258),(-278986),(-253849),(-118889),(-259975),(-321247),(-318257),(-318493),(-294606),(-308526),(-307586),(-297440),(-253661),(-293396),(-285304),(-285540),(-270459),(-275573),(-274633),(-269589),(-207604),(-309128),(-321996),(-314122),(-314358),(-307235),(-309179),(-303451),(-298189),(-287959),(-289043),(-279571),(-285646),(-281640),(-283584),(-268900),(-266057),(-260108),(-309877),(-317861),(-304454),(-303049),(-299043),(-300987),(-292324),(-294054),(-290146),(-283310),(-283382),(-269209),(-273415),(-272475),(-266729),(-259503),(-262295),(-310042),(-303579),(-301330),(-283091),(-299866),(-295860),(-297804),(-285978),(-290895),(-288173),(-276130),(-278206),(-277266),(-256091),(-263078),(-260383),(-257942),(-310067),(-295387),(-286830),(-298916),(-251812),(-292875),(-295712),(-291911),(-293650),(-282475),(-284419),(-279205),(-230947),(-267869),(-246694),(-253597),(-256621),(-310816),(-289376),(-292204),(-273934),(-296614),(-295414),(-293615),(-279694),(-285221),(-276795),(-272807),(-271607),(-269808),(-242578),(-258388),(-255784),(-252268),(-306681),(-298692),(-286962),(-284495),(-288050),(-281496),(-279722),(-274956),(-281086),(-270841),(-270449),(-263326),(-262126),(-260327),(-260575),(-247105),(-246535),(-298489),(-299441),(-289162),(-294538),(-283460),(-285307),(-276688),(-275705),(-264649),(-266488),(-261311),(-266687),(-264313),(-262514),(-248837),(-250110),(-230098),(-235914),(-295306),(-289911),(-295287),(-271824),(-286056),(-280496),(-271570),(-229316),(-260755),(-262141),(-262334),(-247458),(-253103),(-254901),(-237019),(-156530),(-137912),(-267458),(-285776),(-291152),(-284234),(-282435),(-273302),(-251129),(-264330),(-233618),(-251225),(-259839),(-258639),(-256840),(-240594),(-217289),1000000000,70260,(-169456),(-264275),(-277242),(-276042),(-274243),(-265390),(-269121),(-247946),(-254800),(-260176),(-243402),(-250945),(-245385),(-224210),1000000000,1000000000,1000000000,77273,(-162443),(-254745),(-274059),(-272859),(-271060),(-262976),(-259591),(-264967),(-250323),(-255736),(-247324),(-225942),1000000000,1000000000,1000000000,1000000000,1000000000,92600,(-119766),(-212068),(-264529),(-269905),(-268705),(-266906),(-259474),(-257675),(-249056),(-184544),1000000000,1000000000,1000000000,1000000000] (s.val*17+t.val)
def half(s:SumAxis)(j:Axis):ℤ:=atI #[135628,63072,16510,8834,24391,18040,29710,86482,170597,61900,5728,(-24450),(-32126),(-16569),(-22920),(-11250),29138,96869,4556,(-35232),(-49026),(-56702),(-41145),(-47496),(-35826),(-11822),39525,(-36404),(-59808),(-57218),(-64894),(-49337),(-55688),(-44018),(-36398),(-1435),(-60980),(-68000),(-49026),(-56702),(-41145),(-47496),(-35826),(-44590),(-26011),(-73180),(-59808),(-24450),(-32126),(-16569),(-22920),(-11250),(-36398),(-46569),(-81372),(-35232),16510,8834,24391,18040,29710,(-11822),(-54761),(-73180),(-16179),44675,42818,57279,51907,56383,7500,(-52957),(-79471),(-57139),(-12669),(-14526),(-65),(-5437),(-961),(-33460),(-61149),(-74236),(-81715),(-53629),(-55486),(-41025),(-46397),(-41921),(-58036),(-54222),(-66044),(-89907),(-78205),(-80062),(-65601),(-70973),(-66497),(-66228),(-46030),(-41468),(-81715),(-86397),(-88254),(-73793),(-79165),(-74689),(-58036),(-21454),(-508),(-57139),(-78205),(-80062),(-65601),(-70973),(-66497),(-33460),19506,56836,(-16179),(-53629),(-55486),(-41025),(-46397),(-41921),7500,76850,130564,41165,(-12669),(-14526),(-65),(-5437),(-961),64844,150578,220676,114893,44675,42818,57279,51907,56383,138572,240690,327172,205005,118403,116546,131007,125635,130111,228684,336402] (s.val*9+j.val)
def piece:Book:=⟨2048,2,0,(-354870),fee0,fee1,fee2,pair,half⟩
def rowCheck(a:Cell):Bool:=(List.finRange 81).all fun b=>decide ((allowed a=true ∧ allowed b=true) → pair (plus (row a) (row b)) (plus (col a) (col b)) ≤ fee0 a+fee1 b)
def thirdCheck(r:SumAxis):Bool:=(List.finRange 81).all fun c=>decide (allowed c=true → half r (col c) ≤ fee2 c+2048*(2+both r+x c)^2)
def finalCheck(r:SumAxis):Bool:=(List.finRange 17).all fun h=>(List.finRange 9).all fun j=>decide ((-354870) ≤ pair r h+half r j+2048*(0+both h+single j)^2)
theorem attained:allowed 36=true ∧ allowed 70=true ∧ allowed 5=true ∧ trueValue piece 36 70 5=(-354870):=by decide +kernel
end GenuineDivisor16
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open Finset
def chargedWage(i s:Cell):ℤ:=(if i=15 then fee0 s else 0)+(if i=31 then fee1 s else 0)+(if i=63 then fee2 s else 0)
theorem allPrintedFees(q:Board):(∑i,chargedWage i (q i))=fee0 (q 15)+fee1 (q 31)+fee2 (q 63):=by
 classical
 simp [chargedWage,Finset.sum_add_distrib]
theorem exactPrintedDonors:labels 16={15,31,47,63,79}:=by decide +kernel
theorem actualOriginalBank(q:Board)(p80:q 79=9)(p48:q 47=80):bank 256 (fun _=>chargedWage) q 16=trueValue piece (q 15) (q 31) (q 63):=by
 have T:(Nat.totient 16:ℤ)=8:=by decide +kernel
 unfold bank scatter
 rw [allPrintedFees,exactPrintedDonors,T]
 have e0:(15:Cell)∉({31,47,63,79}:Finset Cell):=by decide
 have e1:(31:Cell)∉({47,63,79}:Finset Cell):=by decide
 have e2:(47:Cell)∉({63,79}:Finset Cell):=by decide
 have e3:(63:Cell)∉({79}:Finset Cell):=by decide
 simp only [Finset.sum_insert e0,Finset.sum_insert e1,Finset.sum_insert e2,Finset.sum_insert e3,Finset.sum_singleton]
 have horizontal9:x (9:Cell)= -6:=by decide +kernel
 have vertical9:y (9:Cell)= -8:=by decide +kernel
 have horizontal80:x (80:Cell)=8:=by decide +kernel
 have vertical80:y (80:Cell)=8:=by decide +kernel
 norm_num [trueValue,piece,p80,p48,horizontal9,vertical9,horizontal80,vertical80] <;> ring
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep
def acceptPair (B:Book)(al:Cell→Bool)(a:Cell):Bool:=(List.finRange 81).all fun b=>
 decide ((al a=true ∧ al b=true) → B.P (plus (row a) (row b)) (plus (col a) (col b)) ≤ B.aa a+B.bb b)
def acceptHalf(B:Book)(al:Cell→Bool)(r:SumAxis):Bool:=(List.finRange 81).all fun c=>
 decide (al c=true → B.H r (col c) ≤ B.cc c+B.g*(B.ox+both r+x c)^2)
def acceptEnd(B:Book)(r:SumAxis):Bool:=(List.finRange 17).all fun h=>(List.finRange 9).all fun j=>
 decide (B.lo ≤ B.P r h+B.H r j+B.g*(B.oy+both h+single j)^2)
theorem realFromThreeChecks (B:Book)(al:Cell→Bool)
 (ok0:(List.finRange 81).all (acceptPair B al)=true)
 (ok1:(List.finRange 17).all (acceptHalf B al)=true)
 (ok2:(List.finRange 17).all (acceptEnd B)=true)
 (a b c:Cell)(ha:al a=true)(hb:al b=true)(hc:al c=true):B.lo≤trueValue B a b c:=by
 apply one
 · have z:=List.all_eq_true.mp ok0 a (List.mem_finRange a)
   unfold acceptPair at z
   exact (of_decide_eq_true (List.all_eq_true.mp z b (List.mem_finRange b))) ⟨ha,hb⟩
 · let r:=plus (row a) (row b)
   have z:=List.all_eq_true.mp ok1 r (List.mem_finRange r)
   unfold acceptHalf at z
   exact (of_decide_eq_true (List.all_eq_true.mp z c (List.mem_finRange c))) hc
 · let r:=plus (row a) (row b);let h:=plus (col a) (col b)
   have z:=List.all_eq_true.mp ok2 r (List.mem_finRange r)
   unfold acceptEnd at z
   have z2:=List.all_eq_true.mp z h (List.mem_finRange h)
   exact of_decide_eq_true (List.all_eq_true.mp z2 (col c) (List.mem_finRange _))
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep
def rawPair (al:Cell→Bool)(aa bb:Cell→ℤ)(P:SumAxis→SumAxis→ℤ) (a:Cell):Bool:=
 (List.finRange 81).all fun b=>decide ((al a=true ∧ al b=true) → P (plus (row a) (row b)) (plus (col a) (col b)) ≤ aa a+bb b)
def rawHalf (al:Cell→Bool)(g ox:ℤ)(cc:Cell→ℤ)(H:SumAxis→Axis→ℤ)(r:SumAxis):Bool:=
 (List.finRange 81).all fun c=>decide (al c=true → H r (col c) ≤ cc c+g*(ox+both r+x c)^2)
def rawEnd (g oy lo:ℤ)(P:SumAxis→SumAxis→ℤ)(H:SumAxis→Axis→ℤ)(r:SumAxis):Bool:=
 (List.finRange 17).all fun h=>(List.finRange 9).all fun j=>decide (lo ≤ P r h+H r j+g*(oy+both h+single j)^2)
theorem rawCertificate (al:Cell→Bool)(g ox oy lo:ℤ)(aa bb cc:Cell→ℤ)
 (P:SumAxis→SumAxis→ℤ)(H:SumAxis→Axis→ℤ)
 (p:(List.finRange 81).all (rawPair al aa bb P)=true)
 (h:(List.finRange 17).all (rawHalf al g ox cc H)=true)
 (e:(List.finRange 17).all (rawEnd g oy lo P H)=true)
 (a b c:Cell)(ha:al a=true)(hb:al b=true)(hc:al c=true):
 lo≤g*((ox+x a+x b+x c)^2+(oy+y a+y b+y c)^2)+aa a+bb b+cc c :=
 realFromThreeChecks ⟨g,ox,oy,lo,aa,bb,cc,P,H⟩ al p h e a b c ha hb hc
end RealNineGridDual.ScalarTripleSweep
end

section
namespace DelacorteNinePackedPrices
/-- Fixed radix for signed integer prices after shifting; this is ordinary
base expansion of nine nonnegative integers, not a native decision oracle. -/
def pack (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => f start + 8589934592 * pack f (start+1) n
theorem add (f g:ℕ→ℕ) (start n:ℕ) :
    pack (fun j=>f j+g j) start n=pack f start n+pack g start n:=by
  induction n generalizing start with
  | zero=>rfl
  | succ n ih=>simp only [pack,ih];omega
theorem mul (a:ℕ) (f:ℕ→ℕ) (start n:ℕ) :
    pack (fun j=>a*f j) start n=a*pack f start n:=by
  induction n generalizing start with
  | zero=>simp [pack]
  | succ n ih=>simp only [pack,ih];ring
theorem unique (f g:ℕ→ℕ) (start n:ℕ)
    (bounds:∀j,start≤j→j<start+n→f j<8589934592 ∧ g j<8589934592)
    (eq:pack f start n=pack g start n):
    ∀j,start≤j→j<start+n→f j=g j:=by
  induction n generalizing start with
  | zero=>omega
  | succ n ih=>
    intro j js je
    have H:=bounds start (by omega) (by omega)
    simp only [pack] at eq
    have tail:pack f (start+1) n = pack g (start+1) n:=by
      rcases lt_trichotomy (pack f (start+1) n) (pack g (start+1) n) with h|h|h <;> omega
    by_cases hj:j=start
    · subst j;omega
    · exact ih (start+1) (fun i a b=>bounds i (by omega) (by omega)) tail j (by omega) (by omega)
def extra (k j:ℕ):ℕ:=(k/4294967296^j)%4294967296
theorem nine (a:ℕ) (f target:ℕ→ℕ) (w:ℕ)
    (upper:∀j,j<9→a+f j<8589934592 ∧ target j<4294967296)
    (check:a*pack (fun _=>1) 0 9+pack f 0 9=pack target 0 9+pack (extra w) 0 9):
    ∀j,j<9→target j≤a+f j:=by
  have E:pack (fun j=>a+f j) 0 9=pack (fun j=>target j+extra w j) 0 9:=by
    rw [add,add]
    have scale:=mul a (fun _=>1) 0 9
    simp only [Nat.mul_one] at scale
    rw [scale];exact check
  intro j hj
  have z:=unique (fun t=>a+f t) (fun t=>target t+extra w t) 0 9
      (fun i _ h=>by
        have u:=upper i h
        have t:extra w i<4294967296:=Nat.mod_lt _ (by decide)
        exact ⟨u.1,by omega⟩) E j (Nat.zero_le _) hj
  omega
end DelacorteNinePackedPrices
end

section
namespace RealNineGridDual.ScalarTripleSweep.PackedRows
open DelacorteNinePackedPrices
def axis (j:ℕ):Axis:=⟨j%9,Nat.mod_lt _ (by decide)⟩
def chair (r c:Axis):Cell:=⟨9*r.val+c.val,by omega⟩
theorem recoverSeat(b:Cell):chair (row b) (col b)=b:=Fin.ext (by dsimp [chair,row,col];omega)
theorem recoverAxis(j:Axis):axis j.val=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
def shifted (allow:Cell→Bool)(f:Cell→ℤ)(s:Cell):ℕ:=
  if allow s then (2000000+f s).toNat else 1102000000
def target (B:Book) (k:SumAxis)(c:Axis)(j:ℕ):ℕ:=
  (4000000+B.P k (plus c (axis j))).toNat
def rowFee (allow:Cell→Bool)(B:Book)(r:Axis)(j:ℕ):ℕ:=
  shifted allow B.bb (chair r (axis j))
structure Certificate where
 right:Axis→ℕ
 win:SumAxis→Axis→ℕ
 spare:Cell→Axis→ℕ
def check (allow:Cell→Bool)(B:Book)(C:Certificate)(a:Cell)(r:Axis):Prop:=
 shifted allow B.aa a * pack (fun _=>1) 0 9 + C.right r =
 C.win (plus (row a) r) (col a) + pack (extra (C.spare a r)) 0 9
instance (allow:Cell→Bool)(B:Book)(C:Certificate)(a:Cell)(r:Axis):Decidable (check allow B C a r):=by unfold check;infer_instance
theorem gives (allow:Cell→Bool)(B:Book)(C:Certificate)
  (leftSize:∀a,shifted allow B.aa a<4294967296 ∧ 0≤2000000+B.aa a)
  (rightSize:∀b,shifted allow B.bb b<4294967296 ∧ 0≤2000000+B.bb b)
  (tarSize:∀k t,(4000000+B.P k t).toNat<4294967296 ∧ 0≤4000000+B.P k t)
  (correctRight:∀r,C.right r=pack (rowFee allow B r) 0 9)
  (correctWin:∀k c,C.win k c=pack (target B k c) 0 9)
  (paid:∀a r,check allow B C a r)
  (a b:Cell)(ha:allow a=true)(hb:allow b=true):
  B.P (plus (row a) (row b)) (plus (col a) (col b)) ≤ B.aa a+B.bb b:=by
  let k:=plus (row a) (row b)
  have pay:=paid a (row b)
  unfold check at pay
  rw [correctRight,correctWin] at pay
  have lane:=nine (shifted allow B.aa a) (rowFee allow B (row b)) (target B k (col a))
      (C.spare a (row b)) (by
        intro j hj
        have l:=(leftSize a).1
        have r:=(rightSize (chair (row b) (axis j))).1
        have t:=(tarSize k (plus (col a) (axis j))).1
        exact ⟨by unfold rowFee;omega,t⟩) pay (col b).val (col b).isLt
  simp only [target,rowFee,recoverAxis,recoverSeat,shifted,ha,hb,if_true] at lane
  have h1:=(leftSize a).2
  have h2:=(rightSize b).2
  have ht:=(tarSize k (plus (col a) (col b))).2
  change B.P k (plus (col a) (col b)) ≤ B.aa a+B.bb b
  omega
end RealNineGridDual.ScalarTripleSweep.PackedRows
end

section
namespace RealNineGridDual.ScalarTripleSweep.PackedRows
open DelacorteNinePackedPrices
theorem allRawFromPacked (al:Cell→Bool)(g ox oy lo:ℤ)(aa bb cc:Cell→ℤ)
 (P:SumAxis→SumAxis→ℤ)(H:SumAxis→Axis→ℤ)(C:Certificate)
 (l:∀a,shifted al aa a<4294967296 ∧ 0≤2000000+aa a)
 (r:∀b,shifted al bb b<4294967296 ∧ 0≤2000000+bb b)
 (t:∀k j,(4000000+P k j).toNat<4294967296 ∧ 0≤4000000+P k j)
 (right:∀k,C.right k=pack (rowFee al ⟨g,ox,oy,lo,aa,bb,cc,P,H⟩ k) 0 9)
 (win:∀k c,C.win k c=pack (target ⟨g,ox,oy,lo,aa,bb,cc,P,H⟩ k c) 0 9)
 (ok:∀a r,check al ⟨g,ox,oy,lo,aa,bb,cc,P,H⟩ C a r):
 (List.finRange 81).all (rawPair al aa bb P)=true:=by
 apply List.all_eq_true.mpr
 intro a _
 unfold rawPair
 apply List.all_eq_true.mpr
 intro b _
 apply decide_eq_true
 intro z
 exact gives al ⟨g,ox,oy,lo,aa,bb,cc,P,H⟩ C l r t right win ok a b z.1 z.2
/-- Uniform finite specialization, independent of concrete large arrays. -/
theorem rowsPay (al:Cell→Bool)(B:Book)(C:Certificate)
 (h:∀r:Axis,(List.finRange 9).all (fun c=>(List.finRange 9).all (fun rb=>decide (check al B C (chair r c) rb)))=true):
 ∀a r,check al B C a r:=by
 intro a r
 have f:=List.all_eq_true.mp (h (row a)) (col a) (List.mem_finRange _)
 have g:=List.all_eq_true.mp f r (List.mem_finRange _)
 rw [recoverSeat] at g
 exact of_decide_eq_true g
end RealNineGridDual.ScalarTripleSweep.PackedRows
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open PackedRows DelacorteNinePackedPrices
def rightRadix(r:Axis):ℕ:=(#[32666337878924746043271643552525862912139015619486159782131281787642648075309154399367040,60260441275276503668230318853843679926938651795987034803875059577980377572116301557632,57630682505137720526758380209638526999688058695417173608489838105195879028188872791996,57565853756785352316714264209991982445833175133822056810289303601096816847811063404311,58065482726909885179652304478124621835859722293907414131484366127119140651357907555253,57734046861255329447277737673739649985201706129273266976714903936140107093121978684433,58221285151154223413947262944273806275486813938296126481966181007641594442321212830737,32666337878924500489489274550815212971888255800453615721698146772076771852556980180677347,32666337882720608760416843938986859083875048429956418517588779228492876311334625513254784] : Array ℕ)[r.val]?.getD 0
def targetLine0:Array ℕ:=#[109178608325513621877850681693574863522165557718758803919782890783459154521889642631936,109440798669014647279404183845729234177136803212337410860344883590437471674516781912832,109474057862420983058066673445900676022644378306243654780290476307540194030644138688597,109501922070778922707037504415768274233815366158832337518813939842516635038662574880562,111242516166891214765664572882063834066142811753790571129800045954094865432896624714677,114296848401547500640411348301272725387593540895226889067608281079193964517771829586982,120717058434428733278989684417720301327167768331936460434152536059976446667889330105146,29761345944146011127755553767627099167599459610227747729882547032834147761617639692579892,29761345947596634478638407893377881611183563081160473994103187476733862440233689777976136]
def targetLine1:Array ℕ:=#[109641984181936685752761187968439897323504998220203313987400825788877814075615006413568,109678237295575062426544264085403123903376271245122340728690258960268228271948007199488,109719351824288955180577142342389396896831391248045769825084136087440682652056619171765,109838100780321821843459040213364928810536188383663276699393695024115771546962717338680,109780475226037446314312942887714700969760567387414831065910683369667593448522616675723,110486714336706976755992915959929693920690731637623681247592871217257027707384725253425,113541046571242847862226077810409435203686713150476742873599217428822485968934229517721,120852081273758596034836899544646941748271616200762783938241425666546117647076836273324,29761345944146026846482848340111295239942140219130468446649190641231030987804441566539864]
def targetLine2:Array ℕ:=#[110059561951170096333419051551078047596978922301597722577382280119507038668607205135104,109873346039651838767696498818367744766538630222763619272619513264034616199411461145658,109866350344766798687165094381623620441958287580260127064628103514308465886040665120157,110000394972613957103034228725416537249396327055490083253701793981474034063624883419150,110119143928657642253314134674476891917337835824264449382511544471258426696986399361320,110061518374373266724169296786518783825602187815302367434666810987124422691981503255792,110765267491955837918382881388272296569606124440390143895448503788304085308972029472791,113676069410693125386599799773463476479300570870705462311963995039949467577457263011696,121282524007294972291424382766841399465701531159964692172883853531903622451679184070495]
def targetLine3:Array ℕ:=#[109762511704549128634483221888797438138187547932809084923901533180232905800143850689280,110486595765605506515073594661484826124426400249596058368257789056455188230457941069044,109984862158667512629593950012211369925383289274105658230703814918887590281657168965820,109935566224042279001025588611473274045071604801691876028811189863441357129448330637264,110054315180064620500721339793032752293705098810701500523178034179468668432683252603875,109996689625780244971574017177122928179461595549922849823541256591904673354033044935755,110301180208978838735730621914023155200757203257295665041950565014882505500177066383979,111046310640286840909283707063387924902974986122078529694629738526782157432299334457014,115046899533421443104244946756261629933196366590462208792731834300375631849165667467322]
def targetLine4:Array ℕ:=#[111051883481893972049587853165567975804892973005451472571912353660849324657263624393081,109874027823588789515810169379076360995394654459594716236410495398945145607500707930657,110113897157495409909544984709326596528667961306061420504845243886610940679343606083023,110106901462659972679985425944985162376162043972955394652474345894699757828665477967075,110553944150092877452974571244498424402349858186652213071900842549008424310279262210610,110402350999588853505313038324955729275627886385116155981686117155809144919123096523730,110430215207925273509177081533345105683859895936782574038145479938880778162302384363390,110579733364245451189725440592422578591692292063884350968380399312033707077243814575904,112417140763014868753584916186210111848752787904212314019657370275189189388672075115043]
def targetLine5:Array ℕ:=#[110035195590266050802699406034812841347412437130249013775853422801252347440793032085880,110003062822369641041770531052959209783578651353784680947049229343561661479701746032436,110283839185695400200036008790155445323998387650452710656801978234252096436767959825910,110103759328546212723611235824157709144280079584548833045104002054368312007502616608010,110222508284553328970876572009624000428020367536023133341103528300623136837718588807389,110164882730268953441727476941052593230549914953568762242973718253148262140839445680453,110600157236082597203761533245532346659857350015246979664910085972659316227832047757221,110684431645016902450997726944427573249781006911202360084732034232044348920513399651379,110860776512578148559358743690604866788584605379180483746367324174130219934025948636201]
def targetLine6:Array ℕ:=#[109970366841694845470311680090829579158896318834272598774786442369787510502504558775947,110173004850547062621722989852667453787944668108327010909139318928780659509003395018587,110170870570781830578623842717766385772732988533003110217882307651913964495092779082682,110590997618656265619819102036643061737260721653804588694926961687893199631663016470839,110466320107708143954310010313923926596109680215997778807756813563416839016742592739549,110494184316047697351015131663336759262671201386088744975574979019318484103244065304901,110664511700308891599675816286208117817200699000255453624956784934420724479471677641500,110878710391356905104931988534453853405549297380491904036866254629980095605369241898074,110795947764015290889173862999241547480465807887835146287803808380690283856118377126814]
def targetLine7:Array ℕ:=#[109948164403363994765482521687333339811991906151461537580055477004159978826756429204966,110028852036474444341183085815215266264565514455197064738628768774595939507561366578981,110385839973939197346979525179289277571900365542930290994961700242803345331725201338350,110324301573403049096652788739065426997937945697205177076736087263621939886271353108269,110352165781749952853216386344403440437109392296538413031569843532644474350703836951974,110979851539090840306150637504074222994957665007071291046380200101040406820201459909964,110772737471323623711696990667716532427371845646915013576745369481116575134838509043124,110852624749506121650389614655374163060893498758884412949126151905616953283984949292006,110924982762911463694844515835297901355529451666398586010532013624079504997276349667505]
def targetLine8:Array ℕ:=#[109866498558646226368637271764148274255626475025554649902445524147214959583796200492493,110197756567530339472058016235724378526735326656605633039006428199437658398243627239205,110140131013270703252690733863888742735486754300939438592871395394681208559653308901522,110294688441304536615838398592702259857623842016533909279579729074590524126111618070876,111725189469780617138003876900811725860507259238697133833210221830771722796105717068124,110630718937129181102345834553605701378396357095406018182002103451742706373817278173429,111258404694339411595209214455096170198118317665414235407564816863458142125505719600608,111053780619659154248206745617144527005999024637570126047871633944205251456659302683833,110964140868504799961909319777883699514144113637460264334667965996002423156175378353646]
def targetLine9:Array ℕ:=#[110116357507854808268271155997468790469453447774059081491631994884133819637228858002144,110366127528677623615482979155209731312023107666676656812228669203927495782531690176160,110484342914787575421601182892387139865103868754363892267438953922076818030330908283796,110519914244615041039054189298163926769575693725872435684911655502644736970907845188338,110573241596564892636769018829386749067841598363333201624335277309545367219077283086938,111380414355593723477962701530904373201911577303075789032218944812320410137118874568458,110911762085392146677765433515370995914786788416334947178835821268839890868820090850833,110988951871033325044363035923678132949607283086175324161631969417075025599121008936050,111093175867396462476336180364433092787849699518516497645155854287918917436927580352219]
def targetLine10:Array ℕ:=#[110238930381854211937199859442534893533556140157229958752444964325892918330238338358023,110542620610117552016710169125008209509961481260300472549626408028321674327181074397756,110554240577892049367212287350944331889735340885015874803920044060608683432513870800910,110765386063112577344060910679823763048281969728867281817506249002794993304949252207025,110800957392950861448909283759276197376321746194908679968521044073424253125179418911694,110854284744900713046625372728190831923683254588925727669040158833473331920937208561000,110846933336745422436849741247035008734607455748100033098983917751747191687686456394838,111246221513903388803306470236535987113828458635890033784612294060522721701844494112500,111263117895611381244188212531618168012404024355665621669047703937581407921976269913858]
def targetLine11:Array ℕ:=#[110726168671974831407063577726733369032756420078424374407895288195732408887925265693447,110671655609073483593122740425768757975856086961496451747551807735190044925662718359375,110825116254438423438950511788404423728490704976915065063026164926656884623115327938422,110665756696890896771519578263458750805537798630977094602516181911120113113089128827510,110736128644353788371212987732274942397366202430174202649184566160655959827388300834236,110789455996307691294029621482479226651686010008384692382045026820403082468147068448389,111194880227865585457700407484997779576284565660208791142389149979541096168793767989296,111157144975535412549799460774681157377567041131758512524242207855693618941671847285767,111750356185724215544176247757048800621148287016527854316515080463372846622746896564023]
def targetLine12:Array ℕ:=#[111773536835578756609656702017353585083622156308221124161480578338138676441685694181238,110841597637380381934540990202128579519335858848969816550026065492972966311771122468726,110800512751337062349664181062086103561257321193035017912309730837056513041838038883465,110794791695787242120849737274862713561761287471306333488820537925858964181063984252809,111235757614377120927445701926508665804100761559647072129957005701897331379345018118960,111068424150429825736442541703343150132005875584647898099166622244290764131503611358104,111015126441239479760425576898092026752455253600869781672348357759328457604230769328464,111545198541007147271338004256537749563523565324213712114753327880037045686030879482926,113931115845548175658306574451875301233795314670880973045513331159572561114934623701308]
def targetLine13:Array ℕ:=#[110735624717235116255957370948527716355213728923367960088791472077775484104320780791368,111646013618221613757629557787009245724265541682165438235539355353548091446099562787902,111124093281636031853802929917989285284301038966210682722679061682906257917765284834480,110868750419062570452762365300984408117952048793033319886965955971087745419461734733744,110904321748846548166473786009811714879725450093072101400474604842495828369756915282614,110957649100796399764183552882724881716420468750182619793860828149032644356515055581629,111439225620930464246200914637212046916649788060595841470938047576003646970062221925738,112130050488743494538969275489483473794343552933506226473616730175639756219128326206471,29761345944145011468462026374171945323172114658969145152690952250320519070429075088146550]
def targetLine14:Array ℕ:=#[111221291940229460413554687036853760424787569586884391076931566122843386020154409098100,111018120361516595960920945443492973355238638925307386708701208983802373009623198888720,110858760803927551838350138800120939199755819874047672550681635235900603029244519973037,111355988709154885860848167080171614237050985368939514537627187676396325169706774875654,111132393258558799335564060853305368483738649993198552883116523279099892318414740968118,111297207086669595779141972933891372973196877148496255331378792417201221251797972736445,111924892844026426266135114013339360101783747521483462376307620287389868567275972918354,29761345944144987584968791380715916669691519667997116130119784485589615155545313201679807,29761345947596634478638288737314957030196115383269092897282999768398543541073842414370934]
def targetLine15:Array ℕ:=#[110876101827183517972701807274583881624583819707142112444487400905758479806055281316608,110716742269629807340548135816037529718643348340933639405984904013593652874188012009177,111150831064437817588009712669040847123328233861033420969092408296443574960888338878069,110990374724253704477906839278446999555505201431919980684180993575343344263799644956135,111239729746229086683416321873964717293413649925973042216320592595655036669245253016181,111873551557988622920528727865519635069843213440754119563078206407081776999802376609573,29761345944144981608056454281124459572581667806970053663043815236717687375692864694052396,29761345947596634478638288041510783775370072454406957521779192618212973274874552618911168,29761345947596634479040113321274431335445268449891017739340032441047258411826534418027257]
def targetLine16:Array ℕ:=#[110659264929174380120093893738608774803972826841792751269370075972704018170021924033280,110879570031826792135816636699658248182882017326737004253392542895987674615173992665856,110932897383798149575147186230797658502039884359531148479084227309173370897838764880568,111188388460191283337808184163676982960509781411779122697515069587036766876304699766058,113100703151005728467876746133234087525666214861952710116768123056855850346126182567068,29761345944145124467304085803200122429767218126519660659797673475007948144729669726961583,29761345947596634478638304672516072752787662417958748710965189041310516953853273853979311,29761345947596634479040113321274433271549101471652121035474629037191630592757052925865823,29761345947596634479040113321321209954707151823284116215827845436223955144813562186757734]
def boardWin(r:SumAxis)(c:Axis):ℕ:=((#[targetLine0,targetLine1,targetLine2,targetLine3,targetLine4,targetLine5,targetLine6,targetLine7,targetLine8,targetLine9,targetLine10,targetLine11,targetLine12,targetLine13,targetLine14,targetLine15,targetLine16]:Array (Array ℕ))[r.val]?.getD #[])[c.val]?.getD 0
def residualLine0:Array ℕ:=#[254779285769988250247528020276301576287602182649606150835948244851607897431204583345152,127409985717229400120513653928259653523021790083029880896407456464536012577793139706880,127398082058873329436581867014082308506687744165181161661405532707436915210824078111804,127398989174101467735014349702178504411171401761631308177149790181423072605773239726999,127395904241261519636904197234173273292329547596393560178741628387146618165749154558396,127398581006987537516496525694402461845380523062913038749193781235859858712284387095065,127400737518855629390446369613187581419338432436144363801034663554739212141518271042822,254776279691556815786168200371676170908447421205332838288158778746252173549257207698557,254776598728419920412271649239838536456613468238595317122211159974013299529714749542707]
def residualLine1:Array ℕ:=#[127408426083926782577855267907400618380445216640949660695650230030090862910433404523096,40008598472067569985039661167748360869415873368692473822608920425486332579468939864,28973959745307033002800629959187461339387461872698226855521112486500150448366930266,26325215706094735056119211482870528580933908075815953539934981866974993939643465723,30669734894014145952518045619054141670466936652636356314072652860126079790742775660,28871020579824996526296957886011812963167044995018775905443390253994765050121022133,30110459101327766991259810309973997724853831692493075648952398636669292043617696398,127406129000457874403070315651835967765598324488084327706068726068601764953295595848086,127405469246790570316663391243470215206339448536672563957761668906045180685936663813683]
def residualLine2:Array ℕ:=#[127385259676419559902713961589093467208391623936331380059176522781630361437284535737312,16811506061402494765435736854420790281128976779696189285019416680704014964724145280,5964797895676456368009290057745986098045706990494952948141273804865626130291402452,5248623825007052720987454680244419324805879932708339362824845968777735496259392272,6696256526117091137923328994722823873393948529730830450987917496290981243382731419,4737749127738416463596264409792456780069170305345851302388367780226182290906071760,7082307348708609920117529084685129590054559066724504482306181846643685971973946636,127381698027544256073512260861282208878901499650851692340172141335934294549829580369834,127382657857828886436301528567296285186810409224006651513391515555845067312508206986147]
def residualLine3:Array ℕ:=#[127379709645789028976236767301226009590967227363524008830376918703976183988986466790772,10906456885262812447253829496806347527107263773576667135805602995363855270279231598,1534074886476715208755335402438368456281470263353158791512000407976023252,3247433417831647034569784285033860540793471836447690233507025884805078125,1282397392341337678582062248507351290413646820750148607270392010041581509703392248,2982147542689944503000673730453484250584303879611371481444865944728898605,1332468405216314933902712875920383487928617469803433846184246344513748992,127376497225854570463102950546062272519670901269216292416669630191006241469402838020316,127376612931809037879601560795253469632006885236985797418483500404754467715157796694858]
def residualLine4:Array ℕ:=#[127373374313210670354433057048946237481514009506695918966903129559926817735851646210199,11595419816224843810040516587057085654812441323393825654004770672751201736350373569,1520163554023092944197833451294311844472583085379295306873800140934615904,3400269355619116305061020270383748225559577517813777159148028655979986944,4152424908002418365918247754441742952277636034040355263258674122100575823,3253930765007179464692527355822499100819828152134367673479537534305304576,950884637875207224295357328874449267343017258625726074629283174663585774417477632,127376852244400336044953698375826894895396945069362346401237370784699959254713746162185,127371488900276075595706140362807308290199645966536765199005020003459697809957967692528]
def residualLine5:Array ℕ:=#[127361218228096722954360412257374782186284187015038695250382609538814021152870503678094,8611573468668442770133167119037787944841677229600044763783550092107996754668027779,1359751871312958897596058188912497790275941695495092082738726278789070848,3239857672947806132717004090842861567447570784150013956575333277258219520,367060926575724155476177456112874409316074732351799999229720778934359075890150679,3093519082363563865166456491598075713868228216005720927159576627253346304,616940252575770715953705306652967064282212479855041168071861881265672250298728448,127374175247089180779345513604356719849002232247199561818431496061454859043976882776779,127375539075972064998347036800807748404488227083816259070220009710940949954736094813119]
def residualLine6:Array ℕ:=#[127342938478343900720661137927479440248996596160840862034279737850818881095895021184729,3479783866700566684540266882086584735418433025738006546071651513572446352576801914,4050175700338068999851423140421249434918279008582387432980604971532282633908177464,5609779352155586637646347972633252155356907156466096514686594762276819747341393727,7057412052339550886732832354557799415438222296928667056270451182523748333014556362,5098904654294208992853310519230821651878415300297104691576957226424685509476404991,6750794597301840295002814538978568010727305609727502576277654393701603152494642056,127381783482105620061520048947779409434109977353165771977322871590754613994763824814018,127379886374172969273847277968970848409003204415320826164955145412961610129610565127219]
def residualLine7:Array ℕ:=#[11584310838975504931244369214387423437044475379768703353750682135716721251636806560745,4001988405042712895944599881308878515595413942888228680545247266214376305,17758801150343024292446392229347108735580213215286339892399176305859924687380029673,27778059050112749373351841622703211342080065224841029962919414260064379240228040958,31552302199593698159401885989456146966836635480349582373159991649722480583608911154,29848653189589151704636427086310398185719945122076505508780414549970151150564149371,30993026405710594125537308735856945889411703468381468339621747318005747571136665684,127406550367870706376032833454052244601629571545505096837429635717898073376835825399706,127405764632409796103186062294019351155241352509669323662294104778942571644218764544868]
def residualLine8:Array ℕ:=#[138950507087476193038073054924114420411021195137275399922159677195821984259825717357496,11583017123614562497030629921760475583028424430835347270307064369942130757490627178152,127354242363339726415960563167627931647538266277947987942262139397498790033674881720285,127378347034144649899061213390797717082666119975417336743324185746713517982099300419165,127390571205006765703416740163514272524165687094164880124209931400587566393283098941714,127395356081509322746131258054399005885588638041449574397505522011281648897844315414376,127397512593377349403970170353509600019949696722051243254132825365018740958708836337651,254772463994839488465745243737746713953233952467397902539935565090973765960075314563506,254772311063146518887474396929248655149429893534927596622431274744558020869062417305874]
def residualLine9:Array ℕ:=#[254777475708048902787772147730318649073842583159970802334313757904602349406736116780032,127408354554068350173597136361321052295482747685366879784598570188892391644839752928256,127399242411398808601135480991158317850073219231402879058814516365344418753431439979580,127393952565596516688386186188238257518521375427265342398392427897636754178068184266014,127399875678338201300774862611830632606223014241547349013257194372942353458339303944637,127398834244286588047636378530940103277509338335017898346905603997506047433341754684678,127400824247130250411747492357805873621659263269464722014655283488373094239424696571307,254776598698762824545650155382788936811515506522463835863661946492632210033600642798742,254775622716899409704391978217557191384197965571909320278189861161757198074933477250080]
def residualLine10:Array ℕ:=#[127380920136290205348691156763531611851702474328216427517472463679120725955459490681272,12668001938962881465693277502799190146656359965229955792111912570879378401086414974,2070712624873800767551907495016755754200440948214484417223935534888386560,2139606227646308882130299988906307874560145431232181708425481979164886046817151534,3587238929123892252257175619050513817923601536142645712409845965392305042082539961,1628731530921535628892028367363795908025108472841227263446160032407377804146006510,4095103029944140097230938270538418822431930123025038308784129351588437400129389092,127378890764132109561489520686725483501253752198447896304956008743292993983759601737974,127378233094722110226730474560485500266917114451833658998266336019331938784251063944728]
def residualLine11:Array ℕ:=#[127379646191724124204007061802111594015454760463614340329535675631693700225997852409716,11581987933916235366410900494667449245887637069935778485533530207001442236117410188,846555965566960825251006858235532579461759598001923371905804836783265244610836137,89275704333184603044546257884724418060189295235752446142202933086375652563630321,1377115321621242725065445036140891975398758833378817710156279809380310435974112616,523727622886309093258710035384662113798867833981752697601399560138359885608779776,1587277960909741074685110610089266466180124877298769013000853001874622087220433868,127378002523015009611663166973444863216065285917768892957186656849410637198484251433466,127376657974931728630126279998891962839033898834254087394640449064762470863584585952149]
def residualLine12:Array ℕ:=#[127385290477115381952653918741736552510833740226092757426199748208349378370739884957952,17166524607171284849917172628249736683281774020258914614031805534666120950279492906,7147266711204772487134046195133835672691215690623674658815039442530860069633983908,6224751137954862108742126494242189968081363070791689415711067787855280355361753068,8188700764262404769197972111922047058784548263153889100665673851617298526274401379,4990754842907598543396342867175183532666167739722484498385041900697224694626044050,7935810838621561630413642372725845368583218726435464323776098414839846096955546268,127383506931562558485928238048384620599394763406232575481091928088661055905570318604095,127382627172925316165196169005922959245045621698374886730463171925639093935029542335046]
def residualLine13:Array ℕ:=#[127388943022778973867597536014233873207239563345568255142776811764893923208370633007949,20130107339787257098294135770762193010255659334130585494922330917185411847914993584,10110849443987492005752100872695029936159045301070338399045515235329354005485800753,7905936482395832918993068018723044710227401127999734901345419908229864132435844669,11152283497164071572345792480683858962271505039069971432053058910809461280527715376,8905222212080220943305970669216878202206743436100151162075280096334055289206680716,11254412117017027061992057544418179372744960798170006950381080975715122572540596163,127381346482762226085613648201345529215865642077709223819672312076233443491535166509791,127385846308798968455230647550177031990303725974605508812284296838243179578119226064510]
def residualLine14:Array ℕ:=#[127382795968136895970907822853554228641097865382227538587601521490039895290423542997337,16966899045105349765778190512535149316146646033011169819969073419665625020361783706,6947641149305584673274979488725745324890959396035557380312697759371945661356368507,5109789110297636516661015897292402933374533661151124581465731150520836120817754703,7989075202482164239896365669532519666319882405195597210855357891104787408068092282,5408069532259288785158507435370127567418739410406691970448804529551428799680266710,5414206511340265804001474862617864546304939388462649859437303457230198870269545935,127382233450163693992604738828134344061722495995741794916602232729441310923347885965560,127379304982092936585815159598996147096858779086982137180933367061011609027533708887936]
def residualLine15:Array ℕ:=#[127366122254661243577530285314253203072754182537520902982681008757144702538946486356210,9475150870399149602372015691285975427892826748544048854653751991801980300515475060,1015496624536796346028882264567628255145404482280516408048444248416231056474127452,258216362376945955973031731662962805237080722954424935705627237453024302976745124,1546055979998336858441473259522519692340621488850906983625759873712695215325735707,3300841072262977603621363379604232037505586675853762725330158626910765056,1480517654095030686592179221233084519790444851899242048011998440327948582246167912,127375038824490913750813035357233369701103213726743588444634567597145313897147390864398,127376392926838868949012897481001141776428764799649940372493904223996731430270902853754]
def residualLine16:Array ℕ:=#[127339458694478140894356268772237908162351643811548002100869894996162366684569804095950,447996751058909180125589492489712106141985176820967063667492618,2089854187215387885484661893439391087897160648350925596895135259040940032,1569330189226988334123097337408384808206322443617051044664829555343101263251265265,3112028194889174675705601797449170677752979847872018592898879047949505566093645436,1058455491305490008278483771346815709859458433401263231267517500325647755232954033,3063627098777240304857697464915326490955465728465812946845787434478675363926918949,127377733306407336475257300694252719521792932649629327652765596624976966756465270447396,127377986573363909622014352806448359134291724634580947363012327517216494715830086527496]
def residualLine17:Array ℕ:=#[11585992255903588682546850908994233436190101583156293467976460275718225303195746707582,4270671233559700041437738674153873513730825218271344664024184452698993015,14085412911514283440071864952292823908821520568932384752006396344621846519643128024,24104670811286273156456302754019052698399000416687103623825376787460122364271105610,32135894329510048667322157001938948772013295463909421332029614073901360661374720226,31094460277831579417906456436884180461486696304802559766860273495333967294462435785,32493691882446609582262909051178968786678606909811026195164298804444367004945892534,127407796174958946539110630257373817806672815894176140123645155728886689089710453018187,127407292161651651329736879772802562219076843421565526106925972873683915919683304679931]
def residualLine18:Array ℕ:=#[127383358833482608549952264239173032146314955111599316125064819238407666048197817734717,17029195188585047247384414190045938879637100880112084567501456248832761862202529341,1720091488613263603951553011055257434607246328428182617101691007037900141472251904,5438291267954061353485641688601132426256421710646135467941492881427045073421385564,7643204232007541011349524161258338363243862943723513528964744037479753811759267559,6435261155964778034135351351379779841583517629771463086171540588867105663267946472,8657542931014880326081444711623824738762935887234492718398844202068298183219404801,127383136975837069546867118436300576039111418205069353922200595289825046153234458239424,127382658205205041374793139659821387559057281094496649407043834077720288834932664602166]
def residualLine19:Array ℕ:=#[127379145969898295775242259310691833365826762134709134589860229608060403029537574616666,9260472336921676158215379136334321149332973742901760303068221295887191744074331552,1380820664817401521333820098758371635690313005786259534967921323697855898528532655,623540403951170252318360814073364869064130210908061525025611878715139554623376119,1911380021415546425301176925573181609828984910134687488675552538088946052573984622,1179805600733023805312087153098901852650526799542780341540827541610551417124159488,2423296845374413586884903985224839324906960382763227614329740837101496120601739264,127377221042204844586627052934565939246678465433505160935878938793374036110330468329303,127376531645762509993241496441167203649129972725720594235069295658161135931247975057496]
def residualLine20:Array ℕ:=#[127392351941886960204809725292503105813812120681330246598381951365928435495008682090892,24399014294129000025340944046422135119905247103109428555059681947356923089873260141,13622476135215352908996425187140977065317626386196016100984782509529747140351490454,12705402790159596391874989050567931912666557024550419351072185954613546584591427786,15098362107091395556416217412998236701730013787681398751130932297730329770113236900,12963966525409700449514618312053938382525991070222696874057691423807137740291683276,15827041721985539427279549524008743022567949220166065673277987186655112481327913768,127389937908408174065689606731791806007681377085441995518081351979036478591300066815736,127389664900318687821199809637733734970765071813718388212567661691704827070378046347035]
def residualLine21:Array ℕ:=#[127407960136559466582810000356398367323266532781894638000077522185081776323608029030224,40723383039018140203992775144999660230152666809799445409041460378780667800081264526,29781609568088358931462797185177664632356763775820218637626191189974801728334469815,29540646232052086952776307888028309013070310068393756308654123822526684560076573163,29589047326364013523322642006467980137615277307490396118987118463965344464315357788,29336157402372849522011941836369739301947048533427657751905480662448511635211652290,31355108268785742209119416225445348369063401297916855145621770262749969452579941011,127405930764401012929276264530584481635710117913176863119471147383738777812630208055247,127404971919767071008929177281234849975815031654444551649317075054057068468166716648877]
def residualLine22:Array ℕ:=#[127414500073761098987983185222208800492705093396688722600403051513095811839875368796796,47263320240817292647418732490481567605207225900459038593910738803095387105637347265,35039149381545762666521641377579232486089531313241193567899345941865610875112827310,36080583433970186680732030924710834028143996324522768084680311513235072684034153054,37079869164553068848040172476430387918742582484080992227316159291118400428600260348,36231113149784747878398259675982786417695520085375129823149265854840013480500968079,32771013937469774819337471854274677951528802254778123170644560466653780787132112601,127412726254743681652235550977506475094079808918887698130736911098974379681089596050605,127411836769571033200525435486395197617543715005380347047399726576692118567532646262742]
def residualLine23:Array ℕ:=#[127408052538646525152156230005070987128131069664907490527512280895051755557017695409562,40815785126243456820502339226925962114024421515311600359360560780601482731387737663,28958675189555637769750317376562269829321945366279926032202296637620086833374559988,29633048319396350853843332233973173852277655210535736647665249946993902781454352604,30298389664840208195453437362997316404039859978274875819872323177799277908953668986,27106580724216058125968405114596150711340780195555115516388127789818593748109740495,30373654519045753315988826763503202928468001807236562884747853127984716569731391014,127402900601217757854325623754446003879754947312784213842170163961196272634473958696675,127404955824666519739789341541014145911195230056588182992696568985141200708475370695970]
def residualLine24:Array ℕ:=#[127389771515178352229624509682908174909293277922955559819815354023031409271376450924154,24094365308007946124942094661204800094740943934092972655484756677163127205107319846,13317827148168224840748185869369784751646569760619639654830642132069634094135373647,12400753803445801104074292482400128928760471626727459688824101337119169667313819267,14101044842415038114243760189685507266687429937910183793665730781095366814785990570,12383616573504100640244962131648325735288362991528120973351272180433702538688185710,12389753552798789155971208520965797359647810141566504185471170239505049447838113090,127389199270670223495155047489109435514375395102784553446999089573588912396289754485731,127389452537626959884389279731913421361601924105670088449833328266648507041697506744891]
def residualLine25:Array ℕ:=#[127366329638292985356038987774571395084682288522804543256275322223366241908729891135461,9112142670593279982530710885569075369812767644747390104267205175455681997962326175,662214960050543235300362078562448391393648586320038972269811599773361644698087537,3368914937740531623774021550950667090786344506577187661169630608369922745,1192774315451963066661376960858201233720493438843633557559452705904506533396373296,3218586274912590978777809343231220973132465080665028324398079910657130496,1117509454253789616638656143762859686144570132343485524980165220971559356005889837,127376826191180296444172904925160100113875132774820598210725992833958489332439226353222,127375821261294960604937790080358730444324127800239423832307671174748270698696023322721]
def residualLine26:Array ℕ:=#[127343132082718229473516670946984162704458351961568810405161587163971340044265791339456,991155479958657074766027667230051868808649982058257041077311405433217765,3083274302205036617561906563621481302416127325565939949785300892586631480,5826310558963235173928555950652589927246137449849783019843503805016403850519701133,8031223522951498720860818748784356267382886053270965867287789818807744219494558646,6232509207861401796889271687430241920989516897503714103119120812258689698544807679,7982822426837299714539688387249934848062969422181992178674850248588810748057164226,127382934223889011598140003360636691988942286716548202990413773771543805454439313209255,127382270417498275945636023412847980142103974273501200044463763560361750547977815106589]
def residualLine27:Array ℕ:=#[127378827657444480749293384437843410886463564850030419453931669532792961566923904144956,6301058120027035406727121844168442992745438723532237268005808940306310275871610819,1687962262123152262783968091208563691602948590534313280565168850346180608,3397627280844699820611961318206366024891664637630891005407742249513517640,2038403943021597099978490373919937447209368473467658607451314149153827836909338507,1062739798366572303596584058515079672803506970154970047205923446695566125427589120,1990002846897207233916644024648149086394941410623580154966668423758819520671654637,127376966646984338542959152024366157310722454050574554079952487232816991314937282400664,127375063402070660836276503296237715764866632574061308649535636534436831799945530027573]
def residualLine28:Array ℕ:=#[127382916160325568519431090169386142606923366035510682554133352273630662017465074222496,17819013028982314550984155528314895383933818018363738651988015047612286692226166899,7042474870436212387830637984699538724121584809338299113734408068499283990846446492,6125401525556773921671119181370142754896800608776263063457675296662955149626510032,8640174120540984098029992772082397648381690260712400328936576892543294250063826852,6685719445477246791274809928559432449052844083157129409252795872374784722108198912,7931294947423388220725908886454694843547482463904018299426147763394797275980019845,127382697313274558302634383572308416738985250994415972332444064789048484431911891131323,127382193299966760991213835371343163994321267832497745608476722915346031959409400388421]
def residualLine29:Array ℕ:=#[127408077781321580850434274041064276941895429563502008249506284594043404687495939879054,40083747538185273074705067384744021815052386029891522338945735994717116619115852667,29147416295449645663445572989240626769215266254098684060721841905670629705881226128,29335462650037630188844466436841718848289084117441001446853914817577277552232490279,30447414084022667878290830699083955179748409162510343982394300536012819258298078609,30112543360893379767727762235389857148205087551677994589141901983201339767901101385,30671240189557874419338012880367976847950389031856627622780193187110216930645234247,127405853646869541137728755075642994581621841337044884337063371682353448509727029148831,127404795568415069052308523057575335194894176235163004163607008620611680884424013349332]
def residualLine30:Array ℕ:=#[127434566727038355943194626711374733116201895913272854569715790817576246188200085252246,66407457942944231678872278594659358578310453483672028231111589776579927201036200835,56147236709228088806047731038579653065837949362098324373828224875001523675303740312,53990724841196200737451730242190111480393277701406302170234546085230048240371979974,56984181932871769532488993435278405295388396689871608215766534876071949147155416430,55805186879579535131268468148705111690919469693585087417010130160713952733090497435,56828673154282690587696650884922254072910146830880532368100042990827194254723842565,127431325243289810278039823558355988235868020107835204077168309489807107663509636819480,127431714450158586404401464290715880252916633948628917703892685897369593947131808910832]
def residualLine31:Array ℕ:=#[127443566088216128320896192921671928937534410231936127082068054001585402085607451818945,74124421732374860672071375738774840389502980593705922328778650113311914449625042290,65146597887119413792143707026976092038371395190840255317248318150551089901071804163,63940970655358481320309513663866433218980342450609817445957492497224282306467366494,66338561656256893147015564226605366368596627814431999454404225653304629094255216179,59680516524236792999626776729248355230844630223059274609426825949458942169453152985,66083587472924638805123350758629626400060912114328462801257663811270240815922321883,127440649517069745694894222016468049791554163218343612394418354918026998940977376917305,127440902784026094184415798156406548987538854682824834270904109414432531656041983255016]
def residualLine32:Array ℕ:=#[127434210318987592925484368308392589590849462864395341881224828431252697680799818399779,65135713426423176190391831721974136538970831491106892184406208498855889974502965404,55790828658584018380346788320454690668740490921215461271557864274099419565108194149,54251257041684061082814558534649620510513056789165938429838264073694659353436965568,54305795116726643809677489649434989468477324768974222538967695278072708928480179031,54374922991851211911369911622693139014019266619879951714854726300579377518668621834,53349699833039281310287907682374670881434742855206411625835133722952693766901158389,127430860338051270674573219851071214344011913706395810577106521934165870581486717540969,127431113605007587513117487213653178205758429676964279182580526274921644907527969236457]
def residualLine33:Array ℕ:=#[127407853144669141411348064217799098887216056441776714746862108406473734679467499317498,39859110884819759820645854187012109847172510848038099148190333317780791429225114599,28922779642417465189833902541112104131100362299998677653872494988700040644928996348,28418157719042887560861035333568269759037681711392739744787451001466102453230622688,29947076465798682883210200638717622878301962527538721337086618993163171913019959782,26755267525388244310608447352386191831076129916801386356733822736575064590736679446,30012614785288918698967796318036763887759587818137509795916525440067809776658282981,127405721296511494815732414195942720252804484810440307527584436994997652268902814925426,127404362158625182026255400963241019058779890623959974110963111338649302568187878273845]
def residualLine34:Array ℕ:=#[127381638741996824166593817666552883840663657970862973166288540995111088025248587733640,15971318661799499603362862925625451659449295049342500443279642924545309968021238302,5289845807438000411664974211906674925820263139661564449275721451811292574218509639,4277707157177233901443484634161641898600450587930191486331313065336033160074415227,6331279860610589906042662015267784658774525884747067422050515276188340273222314381,4250843391940666159440727504603932330102595283182369673892957857102365487137866006,6407355260459289104990064898122041560026965229786275500469925948705536914363560285,127380857840144592957669089376917450013699218210385246912036430043236476716889564913069,127381205825029530503603865778588589451512100061640986431591758044535909453063370464567]
def residualLine35:Array ℕ:=#[127361410442965762268173791637995494754645157440645866212748771673622173970147965015501,4192947343372456752813562718038871515759313324270375379015397920021564707816172516,1572546730399023792199204986197919057556789544981664241122381308274678298,3216995638188951675501758616345028761189310378499276823703586338078990848,1447632703793631510565367977334178920615007367950103026944234409513265553016381835,3064402339887785001504969176103180131852662910027269530183932371095530666,1399231607714669154634525628127878311263092516222841770690490179485974406356806589,127376190839986448524449868734660113673163146869205854910774962055495420881663263087208,127374287595072831639406846462481541716945336562975530537240659284327592635626056423120]
def residualLine36:Array ℕ:=#[127373704320664670759834790271856985381687637510018507955943780976159042101441153012950,10185766921849756446961847455349144760311078231375352553045521888440565088325326039,166509025879550571545336754246788094122830150516827071830802079152852130018099200,3159705751536792392725551513136193699304159027724551791688802378243375104,2270682874171413751502849440507228389393679958519514880092787681589274402648767671,2996921593494909730991395131399834638212406795380838342993073566459625472,1424474282914225708013358449681411808395109060492087218465702090310967327075602393,127374976644138706026824578787141937507642769852283881671755896780208141266053727612587,127370885391906668320933726845886083681930238241881124239319302000945452120425060415193]
def residualLine37:Array ℕ:=#[127387942347542533149833047902626287745226410033010149724943641253645514938252499568969,19948313759505117426669930262420626540808243045920970692123688055541540623817591862,9011982516945808066372353200160880678397408431211693113535657749574925425123091531,9321842149586203603588891876043922861892659183359168365087885914245129186389863388,10613734490189199093181672395707492313227160768331941858017731486435353394321377402,8661364072430213434304771677953852036136519388303112555718389061795911716759990619,9875212542041096237245503477096751218776196598720607325921329700970944696676332991,127384826614003713292615911459332541648244989254417128898312861232496508285912589973374,127384162807612259049693425594553551257396435259076469876099777409771341615544317174772]
def residualLine38:Array ℕ:=#[127414456535935645778495586570748015785420467194079837655547933670499309334806429883308,46302709068428220841102621532260628348840517548841502556445817799402452965893000069,36471497525336334472363456720931370534728284998036578414266593177178814454769700349,35378535996977557522667486068344394156197971143317258935880305464404220821664743716,38290012289515002208452380967836830775317997295012953955241533503951475067154908446,35650763198474369771734631937166047803478019014415868796407130392200897998465833592,37281000020933601470434763076973507618305132285792758862562918912624589138854979070,127411678336335931023849416901830011762580836250140547600360481633668846777554243562856,127411774473426939301538647759343603331744124619380645704390172390455603068826239266034]
def residualLine39:Array ℕ:=#[127443126773029345293119349461151268338113476769430934583611815037307387139467125629661,75649056171147220003300458774936870575214708554157565041267713794948341014090912438,63473286405435461040566399719616979096583986479318301309362737471046579221684588229,64261830534767215196461327997876060201589466567994945340968052830678344789297479722,66329182497141713591588766074489301247783887334236468954825274707679082111119702681,64154722852139741959688949135057540958189284710756195713442493222132869401319840095,65099123130143297801098924983304377794235410973428921139216239392498737000238047904,127440943744768388931961953814163894036533045471503777562817874423452974834340814522541,127440439731461057137940466615122479825712471839244309350094233422495547672309725284407]
def residualLine40:Array ℕ:=#[127450779935377591305958253111997060168013625966619852200945770513746885252462696694437,84584615907853928835100988465009657636704824461783219220976223173264032986841199610,73359730778413125469128736842969648924127721307405539821374099985806939034762198070,73552408816967722656692452490879369363754367771439059815894159710677150483379502792,70140710700614355305651628356708892876665717942594379383530386599190197294464581552,73345835729597074022820202710441261374296720073087849382888530145342041709500542734,74359595468894098501201936797042281569335191560720961625550083715156140214960369050,127450068277194712095821992233556239119244222875778577853065586356618678668997971090046,127448116631187595641321784904912923136294779072308117852929041386160932862916411730343]
def residualLine41:Array ℕ:=#[127442075728234961947957705893851368743192918611739000343230507621380167211725623033704,75513347842640859904436395629597535296898714413905597604395318544550346388926005749,63954518328061031712766107584862115245485229867708833234364420810015299819780213297,61804143440759799800486703784818271493459858947728455329567178583183214055652881797,65119618331551100698527089121262955689665148561162228918067836198048616381728466554,60896449253034043009117085505295584885495345035712970636575549304762478398527795393,64854917613741404661332097271316113056910473834666316742826649101765764462349408867,127440563599339527751004813616673977616493622664139769937171112766355529904222005487640,127439473909644356825010074098926068461976477597189809227280533623720257163554782324642]
def residualLine42:Array ℕ:=#[127413594695415058953631567573558133135763891412262951798544646786540198762766526758553,45440868548174728757531167091981368022029706959709062337064989600257617054928383602,34916988727120280234420241625507183756780975956955882899668648078893392505755446071,34240994511532260917627072015827324166055617873313202478041142639380326626374238202,34295532586788555141373282092682427769493133025103911910301972975150953039978099820,34354933926984102441404631382684097154591311165664317157011981362984243994466495639,36511445795665967864134099384548441112252699046183515571096750274654101464628368978,127410607722678822686186335023503544888777854732302485113904052870424294214468096100682,127411309915564799918158687059785373301649153264659942201973789202630855396589080827079]
def residualLine43:Array ℕ:=#[127386370701516156369208185854987670145705060353111802177850519843429899061744618378308,18471733037312939773263511453699606945641764446917927143251963346304649423513392945,7440336489372302368903963617024224025235901481039312651996257425699103651894734662,7288996230461843734360806083301154075420337878067526573788786205341275425872088853,8454906777458652784106834935823836397411755039030873238244855378614034375674782432,7413472726272148641328172653693042955750845224859060872349129154557751571467268995,8311787752881785594710553050201870135878255638668878033873545796414329890673852673,127384115187407288839328701111542038949638956326631043412543483323593836879782883787456,127382599382824342484752435528502148364451931420201580434570380504571370171461128073014]
def residualLine44:Array ℕ:=#[127372186981127442518057855600233663926454105230821669404487560984455794064473636044005,10776538161160677792216606487572497898754279799752503940263292166034486146792293087,757280265125255805868476111944701635715339089237783245469607214485404819122041766,3358077039102557498947909229995678796209913879987891369084948694888887790,1798714318295580664772937886305234136147199322640518175684553082114349248855178575,3240720391191678837279240599721831946234978843875079415756937052683246782,1239438524450544075708956246445890492541773894216228473710944085777242653594758295,127374791608380303166831900840888571575964927687400526869893689949415938810334792477492,127366273045616035222926691823032409713803673106955382018683206603905429023295760571852]
def residualLine45:Array ℕ:=#[127378154558030460205553026739248588435421692484072143985410249683216233056528994788606,10917804510008069434385773727234316729714679236082145215771004796084948643385305067,732037589608353720239171106782730255541992370722235643353456974490612534136017100,797807498276247081062893239735194421809839730148929481795019433180949219370864704,1773471642768487719402916893405895814479342172369865809696696686943482119068864459,2980664745593365936447009819889336833873828040308866118601921648251633664,1248434251441863005883960695200245315612593203304243590517618718908874752,127371364162538680236159804078570727776672864854649490175720991240825818286808646060643,127375418536407780403777990466391489167842167610789050145853243939923948380494861649966]
def residualLine46:Array ℕ:=#[127384937079658810155739726462829421250083113171845222273620323633087125342816455292885,16783252791768916136204430946909742194912780475309681328471644170298332690458535854,7073854526729440779282911363862434485221980813309915051712574800838250094250743840,6160833904988621629733356968696791226566843498494026530715746941818338963011712891,7454810502896368767204419614129685600139549880993241641030031109537631021337468062,5470713052802124481817151737623682111193947330635018218760277433053209769820602718,6869944656950289249766175970249434178343170407392489831264479582675949329739473995,127381661553034965554126494468011956685019985394803368482572462433355499092679871058678,127378519332767372346725254181506562484044516070659742001395570405560224780795056890571]
def residualLine47:Array ℕ:=#[127407189424413457012544230877212848016681306960349113366952437829721354260081565625538,40140717245883195932267257581266996841405171043105128096994646488270226643140069118,29028497819844548088433228669749670569688806774238567090297061241365346652560548614,29735061150038178135075788654412894478819194026145600095731615849702465558880168381,30342159074664278494706002986928646157642563508076559349510839330310622226078235481,28774449977418383105078134451087203300884397018677731223193933535074859135034173243,29619616434891773873343341581306313304351680131781753346676947645382445894427987923,127405171168295369559361788355915595524157836269108514872330649480930128550884828074386,127403907211505619270321551831620865407950549055722760782888359223397097282004464270856]
def residualLine48:Array ℕ:=#[127434009072336340242009730105243690486946017807962998802829364131848405828574226505398,64615806946146552803771591368118833441597529132956224384195196913643671854517924489,55385093177798436065528461387447564653416958807485626887489214739145151064656252111,55247532177829119821513564549231592989621740673938488487419763184935753047307930107,56319419548493880985961710972986367350690485812986259658650608291748274073395209475,54065873906792309739043687145584301515151332314883266891951660146454687440880209568,56358325687513912289181644703354815294897558103581089196174143561016183125461915099,127431309727149651626066908602482638246164520145580747891426814919101578834812777060250,127431020855543806094002831691830900614458132383517392550206899609981663274645503673360]
def residualLine49:Array ℕ:=#[127442492000796112895402073466911717620068726841000128039823322039676291004294623817909,74049620042190161792876760469425849330360181090547045710455957877973515415242559669,64223040183064888086302417858405219876800777140433324176664720068713440506385300520,58606429104367706096119258809405530679722488411799981730374273526016351978299834317,65057901149017157609635796526324433828016838304821496142346043664526930129222937453,62873714968609054999689530937276551351470030031678890192534902918681574403249556053,65030226836903020709762896073654244067293879507884962258135475176289501530265507943,127438533995599256074008769724251035902808046295774059977075872281216533509167110531525,127439828696606047107944291466795146851423934944082515760050862723847041940515664303836]
def residualLine50:Array ℕ:=#[127433587125963172591287602261246343769591296892652148947624987135157060216610658796621,64810800824110832852707518381356587514093851350748868541692278811664775114210747469,52641168039129730046290056322382393868882430016621249108583739050702402992608852098,53751729967577216305188106743997865355098080730266360683157723234357669979513891892,52774907904726891412126066491217029201591624967345146814279062933430265732200362685,53535430345729125976013078581588654701421474005522774728057468414774097564588768443,55691942213991440708777666361431013179069829568975575781907885022623635668250078110,127430057667288290022513252305434219500352120982355649880845610518885340708719431298397,127430490411983167178920713797189495040537030226236934201130884664861401476598433635285]
def residualLine51:Array ℕ:=#[127406606758620419690239255286702257186041475221338585905457755057377437864867562641690,38865383174883311472919906415531239750436933580629411307094757245213245391087447459,28170131061615421261988678546921030266525525082839489357155954271569893154231675719,26019756174527900846592553708946921159973401334841536775490111176130384228664992374,29325504530390180942971866362135125195734927237929986434813746156322408919040530147,28284070479366919277373334688350566481811035357673466656425820752332812157769195770,28828177504999605988857327184527869188349233872324245614946240256058323505242158368,127404985785160446345760423520287053923749843985966416348638964348960609319344631268050,127403329177396924678894757673469546653616560753623554177392800488222502905211511989077]
def residualLine52:Array ℕ:=#[127383259599661744458979781751230152978100178676162486489263757538029974165175160454153,15010707489321891332197748573225833153983256441404560059237873498508224476239539170,4840109332731561803516532780572413310981642424285532452719104744020109892742329490,3801106917384556214120226718265882922983420685460217103248500486082733503374478106,6006019881864784867689527799321624131985858633816449149966400854385184435054106623,3706388988769294732743908520181548640527989286850548119018123180582308522827482585,5957618785652316856017535389199483184542225537574263254192200332090256759042648262,127379897228972175470078966109170006539687713538844746300235371157807613362155691317105,127377612680708233372207809444011043952454700850488823373684255580930029826689337525301]
def residualLine53:Array ℕ:=#[127378930365028415440173352502245823033122471876591417344181153680477093277145215670596,11693611507898087943779917049943474833643379125699308773096036914683800890243162575,917073348451038282875940178016332534737668418524197879303023535153058408535444728,510874701044727269403985650544444730899550045166140161073011816972323623331190550,1958507401656599792170689964704985845137530431288645241877164742973645163046400711,3161296388359967698222733066372192618494176679240335097334496532524704508,1489887533834920717529273579694271383153998724783639781581462557727654599,127366936852006691451427840059682065053108635910674644162468582070769061489237100132244,11556722708618742870660864653142675430902608024794729643637157517004816009822811045111]
def residualLine54:Array ℕ:=#[127385653485315222816284599271099483076867270677799237736460098510868609947064742370394,18250222770341170327228213658779728367308434178674512174417004436155216028190825727,8296734781329192793913877532801842640390231123953964484547269360715266355951109460,7067485963477618793111566271643331323070094666386238798522273183267663916478564252,8540361339356528615649978677870979979143437090418245441748069207284837181548475411,5342415417919171033170476071659028182869065811381292412270752363541080020772508783,3154408097826941330815760013683699201469840403608055555522048952927146454514925568,127382664196736396616748216304655142732060968816279803040642056524549047053859134898176,127380767088803913358184276084568603331372488943061829261658030407221892539586374864753]
def residualLine55:Array ℕ:=#[127379530399635006832614405165166818573820905869087877768524017228645529010265725749166,12603505745485427014259190763519504085425512670674687533994200665208532742215700452,1671227226064736970571578109423510933584324941711557484686075272058335253502105632,760290861628669468900305840027192597167392424422110581073686008567491972657315840,2022540427201157979861001326707723758885137636591931571417558924441804457027592450,223826111644195659482025883684573154449080952573684991449066758405089785513256011,1463264632135428925493386302572679037027470606898858358211319885313631479650071588,127373776459134011729323467256617876119751754366199907392135601068588029133313240286766,127376229196824890715830341535803945481498023901343882437552841232709501317956548690937]
def residualLine56:Array ℕ:=#[127391722496089724021132622792595810203831710181663734733953786712134692267700272737876,23392781039203443045564308864041115534204260639664858233825168276926992782390960672,14080086471717202198068810589773989550148597477424649710948425351133825331236016568,12482271433999487918556690007460528518982328059566946950800975400531846659263538705,14160909352420325325276784834805620312887509332696163237097696197654817304106618421,11808129890188589005213992289375827644769512685024467168108015992302949832067225385,13807511893142342882942075000845893539190266920106766777644848631134453166472542742,127387998969872861561641919707526813419022099273270987692289636367596092998004513122497,127389035454521291711118850689280550186256650338569446840309443708401344533977407623521]
def residualLine57:Array ℕ:=#[127406278488047341690843671924471048621819008218460330628045296860765609505767799769920,39830278654511643862204339670125591005038091379656715835326919980250590050635840842,29673459756862456724051384572979269448056822831962335906946170891910905675812954967,28540434165183403249357196081904831099135929071221445064250342567513291362729689372,29533235539148564798787135617689299914260123335646496710165021014578438466101831419,28627741400165040260597093499810911022421069363568600821914810113480479919250329234,30026973004778722427607119656275196932979822099084583678119885008128529950570705279,127405193516168402698162744365825235206916788279772364257412486352386202783501701701674,127403290271254946116962811613539984128754529372418551658379648755696033549540432111217]
def residualLine58:Array ℕ:=#[127412922406544651830465092006255095984087665623377312425152198452183745218199286090574,45878331061044626515293208823823592608316662671995388905143255763624748363126574725,30242462084667573630971991515893553518052323529214804930541511686797373477566544651,34489021166973210505346194317983243956357034522447657328586608394097816289319102824,35551182002231840691747892092121896130473574011833095791389094240611194299232863378,34509747950820679313493257552850686174712143727263449664516972182559667194815607552,34461346855649701001783154107413199956400725251787645107818077576889073175665862028,127411211462631910242736519053472221790262485593296878443037090296705387318242624017624,127410320587953971057907112186634524052577632370647402004435242447299508454809698447733]
def residualLine59:Array ℕ:=#[127407020715339168939940158267465915375767349871362688651486461720337545835379147788154,37633586929705906890516350586689420096348893273357717340089221965723068330243636083,28724890960473522255276342749374541689378493572855587386351908615248048959674112006,25543155935279382723071967581764492825882398910145711503546574883110509373190037836,29550025391948350083306943035322652976375595710851383829938606956813074941465585548,28508591340505537727743531139516108782438671513528466691316329249003158813693687499,29322146557280087921501238589485450996425989558551952380583262465805630208880138680,127405210306021626752128176887165458632871531453176471287620139184939856211806286858853,127403883937296301731901333504837992121000402220497571067333468600952180564050658551554]
def residualLine60:Array ℕ:=#[127390822675764208184202096008300244325411365390542783673324897107063558070844838355364,22909928026458363747940325611382353901664425289790436661694345479054323680680326924,10740295241690972438406142514477894901926251127645242551717204849484528397639079708,11841130635209437895643120252836886227698138130945030197114166398466417748844072518,14046043599852909026392551942238862164437594013216554831339867586835554723459880095,11392204705780468649548544762767262199390512767091615597387592774901611839499634977,13997642503703176810397806242474171801821430119532899246970000833538006022893975553,127387796449509651017743946116245664543358734417513305742955087916593421405608179079865,127385899341576373869630499679677257847292399633599037946791842409175425622129083889774]
def residualLine61:Array ℕ:=#[127378446354095325193751307237221142712444338667578396207394582147362037661231985337116,11058260314252933979401566608237530575547496806073865074799419996689151721185870736,1226057495867202287000650294363224653101308197017518204621488974343455481,3362471510294168453227178793376023701668878229808745141713804566852539035,946716125933714171696512537273637952581502117231021611474094060269662390513056951,3111609206642139730642669825010458607179018554175476896118156395295014912,387440332110730818873781888630581369117937172700236160918733725726660135948914649,127373558306837638140746931273550365635826301468553412324564084933346132938387999506130,11556308751899809673243781305867718717247810651561200426897785539970493731513906086327]
def residualLine62:Array ℕ:=#[127387702194750395022424065721423048687708221747603249147682544126984108943891317866799,19708160966466042519937289730869783383526480140870722075487154993717806482307892252,9282704421379860612327276944467545686502311353365422828945845741406785339629074203,8525424159647918495951646343798874090750652839699265895823325236197971540173739401,9813263776819347888488887440503155962648662789432841745800122182917556645539185152,6615317855442811945635840784160793804385461793316945598870732551505068439308927527,3120344228924048125877428374263266343156289968233462893070493462686636066,11565241271384641271261162798407185447858431600199876786091090685626814827766801932218,11565241274075932370880555521384577288016626304965399431035137112386514984492390849623]
def residualLine63:Array ℕ:=#[127409844884396166730638338434619102440033313990863003511705705455491548435169383156267,42673900782672822861799643672872792280606231053079649302571761805248090569841183300,31425394067141377966859274152783931070100044181364682088235468093670201772894074221,30693356480676473150255351644182367016183747705608026717534590686477239698793440417,30741757574905848364123812401156949870572724189099118100670900435092216273904615743,25355804335108491573441096667532718217588219020550163051449502708818828476213824812,31313423116154135380124709686172606118023360155094328763548277659024134224839028314,127404871729953140384615398646420330847119739706673755564733803936829859433670483378176,127406220158489239129460365938075656053858607224322634114350604201233002650919654294801]
def residualLine64:Array ℕ:=#[127381772481859320098333159474357347999933674640167287619222179427500857842027765844104,13622707715417478046247406883000244756043895683121174459607343496847249611749992584,2692513453301539650438076354673576526440912751684486027683656699226119973430638921,1749850056530213522256436926524894978169019064065645004100856183890297118630370568,3197482756639983998225424846688279024396310142575442836745990610212316183003176083,1238975357426090175908785589927482235389420036124898011035549421461403645706783944,1778358963165724282411777991052480887482612413989597478262303823302230016,127377908152462126853269254160289178781427518235768092672785511538097724302185015017472,127379085440290812462228519859953614989436301915775608631590709107959439923101209229524]
def residualLine65:Array ℕ:=#[127378978534537713672963491962843618005704123255547553509848117886523077051616477712521,12448344345745501872772009749099117694278035630109986611977184986423489238020511717,831271410347916699121830907855306769925715798105042323518437501691224208573469983,304996366424939466699590820371185853841258171445596595888484867604059514246004736,1198563919859935942984761638127927836386609286301944939512431254610925778093753654,3108562732384844673949091059222083760608526356576569577782974881065863295,639288125303749880645545577097471583067255369838632494132387896826918063111673944,127377131187543203407156790684151531880507814540404932795468221505200068267754410558253,127375990317745318099082614113690332900162023114732983590088727532388625488055016354306]
def residualLine66:Array ℕ:=#[127384673189487350126144798742797482057670661224052690904097769149599055546212798333258,17298874965219008763421332880083974087890398749793209456124441899855466910673190683,6146591475860084394589086130079185845783454574905077085117316041327566240115361217,4934479887481431304876690751034441950918009939541466717105321057182578004316958301,7275332764164639563034611996342587709742303729991615241468736748443353193352598070,5476618449073194641716638477157970948715776704731879905201117327431948993239766399,7090991755173138766136953023298835973460399636360734265131884059591600888375993688,127380643161611186065365418357558745399501397712019183150186576063867412180645510786516,127382071370896669353586818923176906042725059801520907026979809864504104403249765946000]
def residualLine67:Array ℕ:=#[127386958577953240455560445638332256159365858115151429915757770750825960114957571003286,14105213352381472432899966204074358249804219253446017069905048138272345144708716512,8332514537007238413136110747233698794922879832531627939638847311442501598986710814,7189762409922053960395473606543138259049780422128404388514659726745744269729926405,9394675374177625378488802430458462953951697900086802674256164261052950901199812533,6148328359301519978450699309372074064054999663835279925084575339722902650616859293,9346274278038030102469667051361519411076032967275258479921093822306546061580245783,127383910814369568353072276957034361423416419030054433834832355020914417496347059059177,127383491560871868421732272851255088126685711987541114268636334097182050731283832811207]
def residualLine68:Array ℕ:=#[127381771787107282004572308419464322210662861851899361668971045608392939351708619941805,15645595513567689693843956806755570230101895443656224304044336431603937410748161028,2444602590693679267501523380215171473419750366799106892927705165336111466789522987,4246559085018831988594163918944118913923308267716117205393063807828541695894525736,6451472049242752429378715386324109370649731832921244479384412692377359304009769641,4067081346312175534808423160644548913051770117169011976178651593520376467763013106,6403070953134808130767140113798585829093398993437527841298873421656356409174964173,127380532116997279295703137914607029715648160386051172322508910065931970522371951040159,127378280801063236401570206950301198811637012864679248481715780204392302163846069636564]
def residualLine69:Array ℕ:=#[127378305550914396652240544707681980230572612190196820782566342016975189824395973631755,8918422505147330687786069764824009547084459279472273743100917734759634185630127839,985925250884989244252650979670295868624819860186581749611237179360556778,3285581742492086018825414206420112851107682480485609506770238814805819392,592508124879874161996042202540348892036379367510787659146961287195029666732716228,3097455234517304006598355822882016959176353116256675030171969618693849088,246637151521264557348682386969582420731169611298377449938890144140767547984184294,127373804943987713624243116402639260528044592605433665596240975159224134797787293377488,11555753992000191220874634261177260884268596707144443240264992400144478385982078563987]
def residualLine70:Array ℕ:=#[127380445388724261501550012595802867769074260569078336643265403202299468441211246887824,12169632786752694823253776661379126767286740170160771674357341896540383537102215869,2150374891209237943542684568675305373113488804581100178837271299502412772136735552,892178051436665965802693737892551822329328320354581546575946786848135256626708505,3191808944281293797096284294448118345421632572830622901890956215055362997295808420,381303353575288320999926776787127217943831377576122316161518729004412506516500441,1578666638340486815703036716063528016637391344892017703496089102572322816,11558205859833219706934404675953753759827768930761060508632874400825846695946883286298,11558205862524324216762894847698929611121923464451551740509553327353553615696723831222]
def residualLine71:Array ℕ:=#[254772463994841406854669764951399646290168633506807623738781288028877312111057085777487,127404821042671838742518930483792992290445819781264915124821482761014140694987104702738,127394044504512426929508416794933393268956882072337101726360048942974801594830174804065,127393127431167254544261811701115268338118790443387046640196099066490311044596369704853,127393175832261544741115306617822112510611190590153458788461783303451257290126026589182,127383362568489517146310266825488180242509483114942522414638673339477163260917971090005,11575051670013514041731788644146669117034587614057592091387094861564992993566091617051,138950507087474274649150395523944758598882978538559749751285423064822682964010084917741,138950507117131370509493380256627558016474755352229098925082904358235900549498732366855]
def residualLine72:Array ℕ:=#[254776598698764742934574676596441869148450187561873557062507669430535756184582414012723,127408132696424729559436511772101528525213891818246638780580069178213317900858164646944,127397381400940584783725769791333996611266789471356734883681057003271994652426589449269,127395224889072470344300495917176141981411188808940437313050266639589399493662530079632,127393085282848339720306161164805704284408867651534416402413658868455484839600726430655,127395844955709680237024516778148695269637717512908184849933284949090030691117918426441,127395851092689142454649073783260034365680370024685195266529104907614951388907568007197,254772654935994710707293255231736057214109433762070708831100186948516084419875143307107,254773501984784731995418721366503862512657833392401837585991937396547287185009504848896]
def residualLine73:Array ℕ:=#[127410644660357148925413586055154988816172524800339575415718528551080822900900303867083,42496970470551056774552269806410385917132260652935412573340905672341376334682256720,31535049176099859752232572119331354475674316551169330021446807622875267122407424496,30777768913865815589059225124665525811911968729890465840165268617987150847609685048,32065608530318654563090549231091263673568426385967965427068454021594972046200434863,27628687254965796262019488247926656757646207476549961637549807762736417992362673219,31984669857790258957390992631874515235048127615509202634636047736283814698080691569,127408617372455945375715870849117008364934028027359660176394115394095989249332679286906,127407981356167057876485809199191893618829215343556364395651001520749175094730145841392]
def residualLine74:Array ℕ:=#[127386279457349627723500923753069615811172903919231813029620161508835371308594813382096,17444888789748208084049119408120238222762042644604770618438802739778648638064083662,6899355848145359957488821061705767413491534603798083362497552571561197586262054544,5588010439236541794631656964633296686047246818865769692194825527357928510939258499,7635793538151901380379703363640994559546069055700395521872590442888711349798510094,5077135740641961440312404591140472411805960904154783466955714446273200300411113027,8016865301017587105740611542755736377489411197598127066609131103599948335715228230,127382331410272601786830778197902254397721894205262283936641396934790146982354725407568,127383182743369622311134029407368448536917187498006051395118835725728003625944250901418]
def residualLine75:Array ℕ:=#[127379601148601503576303685397992625345383160304863398074644083991287658658315170353177,11231369487662721691628696422368795115263803933306627559812906818270362717310267011,1604197707778242784393701327212308883795775663489614299995088124037300224,135939915943591326793829114872634376046963774457262173926356560045727973902395030,1583572616518879201823818958874552265683784511725571250272363731393057509676705313,2913696237916133829366514618843127682578707417730436147893255173379724886,1402591226480606741993933187716605323750303964738915309799233274519748608,127376883624056355387247095329180852218101574914562109195712254492444481269597179291377,127376110162557544191211022143434542431717039830561961534370335908861548977759754081355]
def residualLine76:Array ℕ:=#[127374152204466065733553540787119792193662331953182692039196502493049806627609047555273,11162010026209569290552476842699772181661057006574335352972333612116389136023292875,1444513943673781443078861752601907182023870273536848493289345449291944595,3356270722624775352164973737514185760193606545351679596386416741591285760,4146898118934635594265119498280835286470128208793717267415102226895474474,3178281154625603660605662173716588829134388571157541434339291406425653248,1012370237184572513715962020786421219995751174642145549155767880535640035909697536,127376048531508954148972926013062210766179484928397957594307416620646158688691087832851,127368779133803551212402037666651087143610121414998854252607198715353312351840363397513]
def residualLine77:Array ℕ:=#[127378635789952171321794306291353672288174207415098734411185670891143302676795605779511,8217301404815381124739403106880127391735713266673979061290301266174455924344884770,1460662951693985386678724939053220753443747845444362374536599795975323648,3340768753336201939229502685790005418860213105509037827875282064920022590,861956316076924655113873076736476878855391465636025014916903321377032964560408009,3194430162744590354241611123311740581128822687564430833853558674539151360,576876189814886124398433224653595983314892897212797980739922698253122981320458240,127373780975025241499790681625739520333662363591261923972141891837656574578173843437930,11555529471137991701562992350400488328939527387017692780104730748124953999421452948861]
def residualLine78:Array ℕ:=#[127383653871726183548985715373139619689278429774249447769608975750181523348126939941708,17517953597540213305589837798796568685226054083397001012797455585514556193368113947,7498695702159998903058876314438982018789820651732622104785185808543271471338812690,5886290861410476683420497583324703994416448268347065269519864157757926984095164563,8540129755294790552289722750569245575925433622540675139243204493093600671943439377,5588820984013472786793101455291569502189306513886981280452725291402944369800566867,5594957962681800861843890084763370166986907594603380697053293725482372953114990955,11562999420744628905292575905443461368081187229042016039675352311143815774866304560739,11562999423435686720493166541522601932787438402607168541625877025562435116955585390205]
def residualLine79:Array ℕ:=#[254771960878213301661090752983956011834029855985851621338083156629595076549707355769415,127404724124693276273967817437043056250609893177730838351874372600387178184015088032398,127393446669955823831095939387953343147165922966832464591713799978340393620142103441480,127393541387886324644288090643595069500979025632185151971055188314337390712543601996432,127393977229311285371608342249440595044502211178752425514882072503443698495788709830407,127390397980039583622837354809803862051328745595630711065718330308102530718153332445066,11575051670013700631522702067319093629481387163633483363631876990578966723341648639442,138950507087474274649150406395884967122465737917060609610462837693604663456809893567651,138950507117131370509493380256627497513229973716879150789627025572080978525751628623777]
def residualLine80:Array ℕ:=#[254772311033491341409777424285851987841266612858205836562727784201080477523930081775890,127404316999707447666523686142172137057751885592522819849553086424430278028845849620517,127393380668464595410382942990095081777020607913158617521860825250411657192254569957434,127391224156596541792597295571887096736803018421025241008112582813941393302445056296800,127384657239840180930588603742916351003351974293576832678702086476559658006972887939577,11573148395444472698921797561899190975205493512931126637258035304331828285389575258907,11575051643047709274729687510074461312094820602691633477781927806943603654177573790491,138950507087474274642871886399577958371376793636097617666533690876854811053384625622890,138950507117131370509493380255165726164540889252231273489647286065838773620850571962522]
def residual(a:Cell)(r:Axis):ℕ:=((#[residualLine0,residualLine1,residualLine2,residualLine3,residualLine4,residualLine5,residualLine6,residualLine7,residualLine8,residualLine9,residualLine10,residualLine11,residualLine12,residualLine13,residualLine14,residualLine15,residualLine16,residualLine17,residualLine18,residualLine19,residualLine20,residualLine21,residualLine22,residualLine23,residualLine24,residualLine25,residualLine26,residualLine27,residualLine28,residualLine29,residualLine30,residualLine31,residualLine32,residualLine33,residualLine34,residualLine35,residualLine36,residualLine37,residualLine38,residualLine39,residualLine40,residualLine41,residualLine42,residualLine43,residualLine44,residualLine45,residualLine46,residualLine47,residualLine48,residualLine49,residualLine50,residualLine51,residualLine52,residualLine53,residualLine54,residualLine55,residualLine56,residualLine57,residualLine58,residualLine59,residualLine60,residualLine61,residualLine62,residualLine63,residualLine64,residualLine65,residualLine66,residualLine67,residualLine68,residualLine69,residualLine70,residualLine71,residualLine72,residualLine73,residualLine74,residualLine75,residualLine76,residualLine77,residualLine78,residualLine79,residualLine80]:Array (Array ℕ))[a.val]?.getD #[])[r.val]?.getD 0
def lanes:Certificate:=⟨rightRadix,boardWin,residual⟩
def paidStripe(r:Axis):Bool:=(List.finRange 9).all fun c=>(List.finRange 9).all fun rb=>decide (check allowed piece lanes (chair r c) rb)
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open PackedRows DelacorteNinePackedPrices
theorem leftSafe:∀a,shifted allowed piece.aa a<4294967296 ∧ 0≤2000000+piece.aa a:=by decide +kernel
theorem rightSafe:∀b,shifted allowed piece.bb b<4294967296 ∧ 0≤2000000+piece.bb b:=by decide +kernel
theorem targetSafe:∀r t,(4000000+piece.P r t).toNat<4294967296 ∧ 0≤4000000+piece.P r t:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open PackedRows DelacorteNinePackedPrices
theorem rightExact:∀r,lanes.right r=pack (rowFee allowed piece r) 0 9:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace DelacorteNinePackedPrices
theorem extended (f:ℕ→ℕ)(start n:ℕ):
 pack f start n+8589934592^n*f (start+n)=pack f start (n+1):=by
 induction n generalizing start with
 | zero=>simp [pack]
 | succ n ih=>
   have h:=ih (start+1)
   change (f start + 8589934592*pack f (start+1) n) + 8589934592^(n+1)*f (start+(n+1)) = f start+8589934592*pack f (start+1) (n+1)
   rw [pow_succ]
   rw [show start+(n+1)=start+1+n by omega]
   rw [←h]
   ring
theorem adjacent (f:ℕ→ℕ)(s:ℕ):
 pack f s 9+8589934592^9*f (s+9)=f s+8589934592*pack f (s+1) 9:=
 extended f s 9
theorem shiftedEqual (f g:ℕ→ℕ)(i k n:ℕ)
 (legal:∀j,j<n→f (i+j)=g (k+j)):pack f i n=pack g k n:=by
 induction n generalizing i k with
 | zero=>rfl
 | succ n ih=>
   have z:=legal 0 (by omega)
   simp only [Nat.add_zero] at z
   simp only [pack,z]
   rw [ih (i+1) (k+1) (fun j hj=>by
     simpa only [Nat.add_assoc,Nat.add_comm 1 j] using legal (j+1) (by omega))]
end DelacorteNinePackedPrices
namespace RealNineGridDual.ScalarTripleSweep.PackedRows
open DelacorteNinePackedPrices
def fullCoefficient (B:Book)(r:SumAxis)(v:ℕ):ℕ:=
 (4000000 + B.P r ⟨v%17,Nat.mod_lt _ (by decide)⟩).toNat
theorem actualSlice (B:Book)(r:SumAxis)(c:Axis):
 pack (target B r c) 0 9=pack (fullCoefficient B r) c.val 9:=by
 apply shiftedEqual
 intro j hj
 change (4000000+B.P r (plus c (axis (0+j)))).toNat=(4000000+B.P r ⟨(c.val+j)%17,_⟩).toNat
 have q:plus c (axis (0+j))=⟨(c.val+j)%17,Nat.mod_lt _ (by decide)⟩:=by
  apply Fin.ext
  change c.val+(0+j)%9=(c.val+j)%17
  omega
 rw [q]
def slide (B:Book)(C:Certificate)(r:SumAxis)(j:Fin 8):Prop:=
 C.win r j.castSucc+8589934592^9*fullCoefficient B r (j.val+9)
 = fullCoefficient B r j.val+8589934592*C.win r j.succ
instance(B:Book)(C:Certificate)(r:SumAxis)(j:Fin 8):Decidable (slide B C r j):=by unfold slide;infer_instance
theorem compressedWindows (B:Book)(C:Certificate)
 (zero:∀r,C.win r 0=pack (fullCoefficient B r) 0 9)
 (moves:∀r j,slide B C r j):∀r c,C.win r c=pack (target B r c) 0 9:=by
 intro r c
 rw [actualSlice]
 refine Fin.induction (zero r) ?_ c
 intro j ih
 have b:=moves r j
 unfold slide at b
 have l:=adjacent (fullCoefficient B r) j.val
 change C.win r j.castSucc=pack (fullCoefficient B r) j.val 9 at ih
 change C.win r j.succ=pack (fullCoefficient B r) (j.val+1) 9
 rw [ih] at b
 omega
end RealNineGridDual.ScalarTripleSweep.PackedRows
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open PackedRows DelacorteNinePackedPrices
theorem firstWindow:∀r,lanes.win r 0=pack (fullCoefficient piece r) 0 9:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open PackedRows DelacorteNinePackedPrices
theorem everySlide:∀r j,slide piece lanes r j:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open PackedRows DelacorteNinePackedPrices
theorem windowExact:∀r c,lanes.win r c=pack (target piece r c) 0 9:=compressedWindows piece lanes firstWindow everySlide
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
theorem allPackedStripes:∀r,paidStripe r=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open PackedRows DelacorteNinePackedPrices
theorem coversAllChecks:∀a r,check allowed piece lanes a r:=rowsPay allowed piece lanes allPackedStripes
theorem rawLeft:∀a,shifted allowed fee0 a<4294967296 ∧ 0≤2000000+fee0 a:=by
 simpa only [piece] using leftSafe
theorem rawRight:∀b,shifted allowed fee1 b<4294967296 ∧ 0≤2000000+fee1 b:=by
 simpa only [piece] using rightSafe
theorem rawTarget:∀k t,(4000000+pair k t).toNat<4294967296 ∧ 0≤4000000+pair k t:=by
 simpa only [piece] using targetSafe
theorem rawBF:∀r,lanes.right r=pack (rowFee allowed (⟨2048,2,0,(-354870),fee0,fee1,fee2,pair,half⟩:Book) r) 0 9:=by
 simpa only [piece] using rightExact
theorem rawWindows:∀r c,lanes.win r c=pack (target (⟨2048,2,0,(-354870),fee0,fee1,fee2,pair,half⟩:Book) r c) 0 9:=by
 simpa only [piece] using windowExact
theorem rawChecks:∀a r,check allowed (⟨2048,2,0,(-354870),fee0,fee1,fee2,pair,half⟩:Book) lanes a r:=by
 simpa only [piece] using coversAllChecks
theorem allPair:(List.finRange 81).all rowCheck=true:=allRawFromPacked allowed 2048 2 0 (-354870) fee0 fee1 fee2 pair half lanes rawLeft rawRight rawTarget rawBF rawWindows rawChecks
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
theorem allSweepX : (List.finRange 17).all thirdCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
theorem allSweepY : (List.finRange 17).all finalCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
theorem forAnyThreeSeats(a b c:Cell)(ha:allowed a=true)(hb:allowed b=true)(hc:allowed c=true):piece.lo≤trueValue piece a b c:=by
 change (-354870) ≤ 2048*((2+x a+x b+x c)^2+(0+y a+y b+y c)^2)+fee0 a+fee1 b+fee2 c
 exact rawCertificate allowed 2048 2 0 (-354870) fee0 fee1 fee2 pair half allPair allSweepX allSweepY a b c ha hb hc
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
open ActualStrictFirstSevenPins
theorem literalSevenPinFloor(q:Board)(h:Holds q):(-354870:ℤ)≤bank 256 (fun _=>chargedWage) q 16:=by
 rw [actualOriginalBank q h.p80 h.p48]
 exact forAnyThreeSeats (q 15) (q 31) (q 63) (notOnFixedChairs q h 15 (by decide +kernel)) (notOnFixedChairs q h 31 (by decide +kernel)) (notOnFixedChairs q h 63 (by decide +kernel)) 
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor16
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor23
def allowed (s:Cell):Bool:=s.val != 0 && s.val != 8 && s.val != 9 && s.val != 71 && s.val != 72 && s.val != 79 && s.val != 80
def atI (t:Array ℤ)(s:ℕ):ℤ:=t[s]?.getD 0
def fee0(s:Cell):ℤ:=atI #[0,7799,(-433117),(-636821),(-691399),(-627612),(-415565),46299,0,0,(-559149),(-804351),(-909032),(-933900),(-904418),(-793234),(-537586),57060,(-432018),(-804348),(-938620),(-951006),(-929275),(-947730),(-930409),(-785898),(-401055),(-636872),(-908904),(-951020),(-865517),(-820463),(-863411),(-942808),(-894973),(-602390),(-693205),(-933755),(-929130),(-820461),(-790031),(-818355),(-924979),(-922483),(-660431),(-628632),(-904419),(-947730),(-863461),(-818405),(-862545),(-939913),(-892249),(-590293),(-413481),(-793381),(-930514),(-942812),(-925025),(-939931),(-922229),(-774806),(-364148),45457,(-537590),(-785854),(-894907),(-922552),(-892508),(-774807),(-516038),0,0,55498,(-398905),(-605054),(-662946),(-598635),(-381547),0,0] s.val
def fee1(s:Cell):ℤ:=atI #[0,(-8061),(-343510),(-470293),(-505544),(-463455),(-326293),30096,0,0,(-437080),(-575329),(-614246),(-622361),(-610053),(-562290),(-414314),41648,(-342553),(-575184),(-603988),(-543174),(-519027),(-538747),(-595780),(-556753),(-313399),(-470482),(-614152),(-543027),(-403631),(-345142),(-401993),(-534632),(-601865),(-439136),(-507481),(-622361),(-519019),(-345142),(-299825),(-342889),(-514419),(-612443),(-474227),(-464473),(-610054),(-538739),(-401990),(-342833),(-401145),(-530743),(-597463),(-426602),(-324063),(-562300),(-595797),(-534595),(-514359),(-530744),(-588390),(-543998),(-276538),29259,(-414338),(-556760),(-601865),(-612445),(-597759),(-544044),(-393528),0,0,40083,(-311297),(-441826),(-476674),(-434890),(-293881),0,0] s.val
def fee2(s:Cell):ℤ:=atI #[0,(-8061),(-298146),(-412933),(-441032),(-406111),(-280929),30113,0,0,(-380775),(-489314),(-506727),(-495752),(-502526),(-476267),(-358570),41655,(-297186),(-489168),(-472607),(-399815),(-368492),(-395380),(-464400),(-470721),(-268022),(-413122),(-506632),(-399667),(-229244),(-173094),(-227606),(-391274),(-494329),(-381794),(-442970),(-495752),(-368483),(-173094),(-113279),(-170859),(-364583),(-485854),(-409798),(-407130),(-502527),(-395372),(-227600),(-170803),(-226745),(-387376),(-489945),(-369251),(-278697),(-476276),(-464414),(-391236),(-364584),(-387376),(-456997),(-457983),(-231161),29275,(-358499),(-470728),(-494329),(-485855),(-490240),(-458030),(-336937),0,0,40091,(-265921),(-384483),(-412266),(-377539),(-248505),0,0] s.val
def pair(s t:SumAxis):ℤ:=atI #[1000000000,1000000000,(-262),(-441178),(-776627),(-980331),(-1107114),(-1161692),(-1196943),(-1154854),(-1091067),(-953905),(-741858),(-385469),76395,1000000000,1000000000,1000000000,1000000000,(-567210),(-902659),(-1147861),(-1274644),(-1379325),(-1414576),(-1439444),(-1409962),(-1367873),(-1256689),(-1119527),(-863879),(-507490),87156,1000000000,1000000000,(-440079),(-996229),(-1241431),(-1379680),(-1484361),(-1523278),(-1548146),(-1556261),(-1543953),(-1514471),(-1466708),(-1355524),(-1207548),(-951900),(-495938),98708,1000000000,(-901702),(-1241428),(-1379677),(-1513949),(-1552866),(-1565252),(-1573367),(-1561976),(-1570091),(-1557783),(-1540462),(-1492699),(-1349987),(-1200212),(-850985),(-359407),(-774571),(-1146901),(-1379532),(-1513804),(-1542608),(-1565266),(-1573381),(-1561073),(-1534400),(-1557054),(-1565169),(-1552861),(-1526189),(-1487162),(-1342651),(-1099297),(-714454),(-979425),(-1274830),(-1484088),(-1552772),(-1565158),(-1556261),(-1561882),(-1544561),(-1546800),(-1540485),(-1552871),(-1546343),(-1549595),(-1532274),(-1451726),(-1225034),(-915789),(-1107354),(-1379386),(-1523056),(-1565172),(-1573367),(-1561976),(-1570091),(-1557783),(-1528967),(-1554159),(-1563449),(-1549966),(-1560173),(-1544673),(-1496838),(-1334109),(-1041526),(-1163687),(-1416385),(-1547907),(-1573381),(-1561060),(-1544760),(-1557784),(-1565173),(-1554177),(-1563463),(-1549984),(-1532282),(-1545193),(-1555251),(-1524348),(-1369200),(-1099567),(-1200686),(-1441236),(-1556116),(-1561882),(-1534502),(-1546803),(-1529013),(-1554065),(-1546345),(-1549595),(-1520805),(-1536120),(-1518799),(-1541778),(-1534926),(-1396710),(-1134658),(-1157678),(-1411900),(-1543809),(-1570091),(-1556964),(-1540485),(-1554083),(-1563451),(-1549595),(-1560175),(-1545489),(-1528168),(-1541796),(-1552356),(-1519946),(-1366476),(-1087033),(-1093105),(-1368892),(-1514473),(-1557784),(-1565173),(-1552885),(-1563465),(-1549967),(-1520776),(-1545193),(-1555255),(-1540567),(-1552374),(-1537376),(-1489712),(-1318851),(-1016895),(-952695),(-1257854),(-1466719),(-1540568),(-1552866),(-1546200),(-1549985),(-1532283),(-1536120),(-1527977),(-1540275),(-1534995),(-1537394),(-1519692),(-1436247),(-1201408),(-866831),(-737544),(-1117444),(-1355681),(-1492814),(-1526311),(-1549595),(-1560175),(-1545489),(-1518904),(-1541778),(-1552358),(-1537672),(-1510619),(-1466227),(-1318804),(-1051344),(-640686),(-384222),(-861653),(-1207719),(-1350141),(-1487274),(-1532379),(-1544677),(-1555257),(-1541796),(-1552376),(-1537690),(-1519988),(-1466273),(-1318850),(-1168334),(-792576),1000000000,74716,(-508331),(-951928),(-1200192),(-1342614),(-1451667),(-1496772),(-1524417),(-1534997),(-1520311),(-1490267),(-1436552),(-1318851),(-1168335),(-909566),1000000000,1000000000,1000000000,84757,(-497507),(-848887),(-1097151),(-1227680),(-1336733),(-1371581),(-1399226),(-1369182),(-1327398),(-1209697),(-1068688),(-809919),1000000000,1000000000,1000000000,1000000000,1000000000,95581,(-358822),(-710202),(-916351),(-1046880),(-1104772),(-1139620),(-1097836),(-1033525),(-892516),(-675428),1000000000,1000000000,1000000000,1000000000] (s.val*17+t.val)
def half(s:SumAxis)(j:Axis):ℤ:=atI #[532311,204701,92472,(-24035),(-51818),(-17091),105170,226263,579847,284503,1949,(-110280),(-181731),(-209514),(-174787),(-97582),23511,332039,81751,(-155747),(-267976),(-294371),(-322154),(-287488),(-255278),(-134185),129287,(-75945),(-273524),(-380616),(-404217),(-395743),(-400128),(-367918),(-255231),(-28409),(-204378),(-386164),(-448200),(-471801),(-463327),(-467712),(-435502),(-367871),(-166499),(-317018),(-453748),(-470728),(-494329),(-485855),(-490240),(-458030),(-435455),(-279139),(-384602),(-479999),(-464414),(-471801),(-463327),(-467712),(-456997),(-467417),(-346723),(-420442),(-502527),(-441886),(-404217),(-395743),(-400128),(-434469),(-489945),(-387270),(-442970),(-495752),(-382495),(-309703),(-293000),(-305268),(-374288),(-485854),(-409798),(-420442),(-506632),(-450079),(-416615),(-405640),(-412414),(-441872),(-494329),(-387270),(-390594),(-489168),(-472607),(-484199),(-473224),(-479998),(-464400),(-471801),(-359266),(-323010),(-466640),(-489314),(-506727),(-495752),(-502526),(-476267),(-448193),(-291682),(-210370),(-399056),(-466786),(-484199),(-473224),(-479998),(-453739),(-380609),(-179042),(-94434),(-290663),(-399202),(-416615),(-418504),(-412414),(-386155),(-268458),(-65270),63262,(-178023),(-286562),(-322821),(-350920),(-315999),(-273515),(-155818),92426,266014,(-20327),(-128866),(-210181),(-238280),(-203359),(-115819),1878,295178,513822,182425,62302,(-52485),(-80584),(-45663),79519,204630,542986] (s.val*9+j.val)
def piece:Book:=⟨5632,0,0,(-2034814),fee0,fee1,fee2,pair,half⟩
def rowCheck(a:Cell):Bool:=(List.finRange 81).all fun b=>decide ((allowed a=true ∧ allowed b=true) → pair (plus (row a) (row b)) (plus (col a) (col b)) ≤ fee0 a+fee1 b)
def thirdCheck(r:SumAxis):Bool:=(List.finRange 81).all fun c=>decide (allowed c=true → half r (col c) ≤ fee2 c+5632*(0+both r+x c)^2)
def finalCheck(r:SumAxis):Bool:=(List.finRange 17).all fun h=>(List.finRange 9).all fun j=>decide ((-2034814) ≤ pair r h+half r j+5632*(0+both h+single j)^2)
end GenuineDivisor23
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
open Finset
def chargedWage(i s:Cell):ℤ:=(if i=22 then fee0 s else 0)+(if i=45 then fee1 s else 0)+(if i=68 then fee2 s else 0)
theorem allPrintedFees(q:Board):(∑i,chargedWage i (q i))=fee0 (q 22)+fee1 (q 45)+fee2 (q 68):=by
 classical
 simp [chargedWage,Finset.sum_add_distrib]
theorem exactPrintedDonors:labels 23={22,45,68}:=by decide +kernel
theorem actualOriginalBank(q:Board):bank 256 (fun _=>chargedWage) q 23=trueValue piece (q 22) (q 45) (q 68):=by
 have T:(Nat.totient 23:ℤ)=22:=by decide +kernel
 unfold bank scatter
 rw [allPrintedFees,exactPrintedDonors,T]
 have e0:(22:Cell)∉({45,68}:Finset Cell):=by decide
 have e1:(45:Cell)∉({68}:Finset Cell):=by decide
 simp only [Finset.sum_insert e0,Finset.sum_insert e1,Finset.sum_singleton]
 norm_num [trueValue,piece] <;> ring
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def firstBand0:List Cell:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
theorem paidBand0:firstBand0.all rowCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor23
def listRows3:List Cell:=[27,28,29,30,31,32,33,34,35]
theorem holdsRows3: listRows3.all rowCheck=true:=by decide +kernel
end GenuineDivisor23
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor23
def listRows4:List Cell:=[36,37,38,39,40,41,42,43,44]
theorem holdsRows4: listRows4.all rowCheck=true:=by decide +kernel
end GenuineDivisor23
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def slice0:List Cell:=[45,46,47,48]
theorem paidSlice0:slice0.all rowCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def slice1:List Cell:=[49,50,51,52,53]
theorem paidSlice1:slice1.all rowCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def listRows5:=slice0++slice1
theorem holdsRows5:listRows5.all rowCheck=true:=by simp [listRows5,paidSlice0,paidSlice1]
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor23
def listRows6:List Cell:=[54,55,56,57,58,59,60,61,62]
theorem holdsRows6: listRows6.all rowCheck=true:=by decide +kernel
end GenuineDivisor23
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def tail70:List Cell:=[63,64,65,66]
theorem tailPaid70:tail70.all rowCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def tail71:List Cell:=[67,68,69,70,71]
theorem tailPaid71:tail71.all rowCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def listRows7:=tail70++tail71
theorem holdsRows7:listRows7.all rowCheck=true:=by simp [listRows7,tailPaid70,tailPaid71]
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def tail80:List Cell:=[72,73,74,75]
theorem tailPaid80:tail80.all rowCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def tail81:List Cell:=[76,77,78,79,80]
theorem tailPaid81:tail81.all rowCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def listRows8:=tail80++tail81
theorem holdsRows8:listRows8.all rowCheck=true:=by simp [listRows8,tailPaid80,tailPaid81]
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
def allBands:=firstBand0++listRows3++listRows4++listRows5++listRows6++listRows7++listRows8
theorem allBandsCover: ∀a:RealNineGridDual.Cell,a∈allBands:=by decide +kernel
theorem allBandsPaid:allBands.all rowCheck=true:=by simp [allBands,paidBand0,holdsRows3,holdsRows4,holdsRows5,holdsRows6,holdsRows7,holdsRows8]
theorem allPair:(List.finRange 81).all rowCheck=true:=List.all_eq_true.mpr (fun x _=>List.all_eq_true.mp allBandsPaid x (allBandsCover x))
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
theorem allSweepX : (List.finRange 17).all thirdCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
theorem allSweepY : (List.finRange 17).all finalCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
theorem forAnyThreeSeats(a b c:Cell)(ha:allowed a=true)(hb:allowed b=true)(hc:allowed c=true):piece.lo≤trueValue piece a b c:=by
 change (-2034814) ≤ 5632*((0+x a+x b+x c)^2+(0+y a+y b+y c)^2)+fee0 a+fee1 b+fee2 c
 exact rawCertificate allowed 5632 0 0 (-2034814) fee0 fee1 fee2 pair half allPair allSweepX allSweepY a b c ha hb hc
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
open ActualStrictFirstSevenPins
theorem literalSevenPinFloor(q:Board)(h:Holds q):(-2034814:ℤ)≤bank 256 (fun _=>chargedWage) q 23:=by
 rw [actualOriginalBank q]
 exact forAnyThreeSeats (q 22) (q 45) (q 68) (notOnFixedChairs q h 22 (by decide +kernel)) (notOnFixedChairs q h 45 (by decide +kernel)) (notOnFixedChairs q h 68 (by decide +kernel)) 
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor23
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor25
def allowed (s:Cell):Bool:=s.val != 0 && s.val != 8 && s.val != 9 && s.val != 71 && s.val != 72 && s.val != 79 && s.val != 80
def atI (t:Array ℤ)(s:ℕ):ℤ:=t[s]?.getD 0
def fee0(s:Cell):ℤ:=atI #[0,727,(-277245),(-379924),(-396669),(-366538),(-263953),30875,0,0,(-349945),(-445375),(-461512),(-443344),(-457165),(-436684),(-334918),41469,(-274512),(-441667),(-418393),(-334570),(-301387),(-332372),(-414753),(-430955),(-254906),(-370050),(-456095),(-334570),(-156129),(-101707),(-155979),(-332372),(-453483),(-349716),(-387714),(-437928),(-301644),(-103019),(-37171),(-101938),(-303666),(-437750),(-365758),(-366874),(-456095),(-333683),(-157291),(-101938),(-156210),(-330555),(-450710),(-340986),(-263339),(-443259),(-421178),(-333683),(-302995),(-330555),(-411903),(-424285),(-222878),22838,(-341103),(-437140),(-453683),(-437103),(-453375),(-426753),(-321885),0,0,38994,(-251124),(-350269),(-367609),(-345831),(-240359),0,0] s.val
def fee1(s:Cell):ℤ:=atI #[0,12681,(-91025),(-75535),(-58138),(-73391),(-84276),45745,0,0,(-98416),2110,115831,152088,117422,4782,(-90618),48973,(-88101),4506,197905,399179,475126,401815,196726,9385,(-76572),(-72923),119066,401553,688084,778377,686299,400367,117801,(-60414),(-58554),154803,478559,780685,868806,776095,468640,149684,(-47833),(-70489),121204,403826,687894,777984,685911,401030,116713,(-52131),(-78855),9302,198741,399600,469863,403546,197723,10756,(-47704),45681,(-89370),8188,115766,150785,117385,10886,(-82846),0,0,53139,(-74641),(-64251),(-52010),(-63508),(-68835),0,0] s.val
def fee2(s:Cell):ℤ:=atI #[0,24065,(-29510),10844,49798,10885,(-26849),47322,0,0,(-1360),139342,274324,328130,272158,137130,481,53847,(-32331),137132,385156,615121,712966,612234,380732,137540,(-21906),11086,274722,615598,922964,1029145,919025,612071,268497,20129,51756,331361,717040,1034343,1135776,1030954,709418,321837,62172,10795,276174,614796,922476,1029280,920762,609825,268066,26330,(-25663),135887,381325,611379,705128,608493,379264,135436,4398,45746,(-529),138188,269577,319836,266617,136662,1281,0,0,52932,(-17794),17820,56485,17820,(-16806),0,0] s.val
def pair(s t:SumAxis):ℤ:=atI #[1000000000,1000000000,13408,(-264564),(-368270),(-470949),(-487694),(-472204),(-454807),(-470060),(-480945),(-450814),(-348229),(-218208),76620,1000000000,1000000000,1000000000,1000000000,(-337264),(-440970),(-536400),(-552537),(-537047),(-548190),(-534903),(-545788),(-530556),(-541441),(-520960),(-419194),(-289173),79848,1000000000,1000000000,(-261831),(-448361),(-543791),(-559928),(-541760),(-555581),(-535100),(-505778),(-535993),(-552130),(-533962),(-547783),(-527302),(-425536),(-285945),90442,1000000000,(-438046),(-540083),(-549613),(-531630),(-545266),(-529486),(-540371),(-532285),(-544508),(-529018),(-538084),(-526874),(-537759),(-521573),(-411490),(-205933),(-362613),(-529768),(-554511),(-534435),(-516267),(-530088),(-511319),(-522204),(-551899),(-528775),(-513285),(-521926),(-511141),(-522026),(-544101),(-507527),(-331478),(-458151),(-544196),(-536344),(-547120),(-531630),(-515719),(-529486),(-541584),(-536166),(-541735),(-526245),(-509345),(-524101),(-534986),(-528368),(-530055),(-426288),(-475815),(-529018),(-554511),(-534284),(-518794),(-527654),(-516650),(-527535),(-549126),(-516509),(-499820),(-513643),(-497676),(-509296),(-541328),(-514322),(-442330),(-460637),(-544196),(-541675),(-540367),(-528165),(-544708),(-529218),(-544400),(-533877),(-537959),(-526766),(-537651),(-511029),(-504869),(-514903),(-527282),(-426172),(-446268),(-531360),(-509279),(-535556),(-552099),(-535519),(-551791),(-526054),(-448679),(-528221),(-544358),(-527721),(-543993),(-519530),(-488475),(-511124),(-413591),(-458203),(-534950),(-531037),(-541784),(-525204),(-541476),(-525763),(-532338),(-525020),(-530347),(-520673),(-530255),(-513675),(-529947),(-513801),(-501187),(-417889),(-466569),(-526584),(-545465),(-526606),(-510026),(-526298),(-505175),(-521199),(-542853),(-508226),(-497554),(-514097),(-497517),(-513789),(-536329),(-502841),(-413462),(-445729),(-534950),(-527298),(-530736),(-520346),(-511929),(-519603),(-529565),(-527120),(-528124),(-517734),(-505493),(-516991),(-522318),(-520596),(-498414),(-388690),(-342194),(-522114),(-545465),(-524172),(-507592),(-523864),(-501436),(-506763),(-540080),(-512391),(-502001),(-505814),(-501258),(-506585),(-533556),(-471989),(-270582),(-217658),(-419958),(-532629),(-532538),(-520346),(-532230),(-519603),(-524930),(-526105),(-525351),(-514961),(-502720),(-514218),(-519545),(-507131),(-369589),1000000000,68519,(-295422),(-430473),(-526510),(-543053),(-526473),(-542745),(-516123),(-490013),(-519986),(-536529),(-519949),(-536221),(-509599),(-404731),1000000000,1000000000,1000000000,75977,(-287964),(-415744),(-511781),(-528324),(-517934),(-528016),(-517626),(-522518),(-516883),(-522210),(-495588),(-390720),1000000000,1000000000,1000000000,1000000000,1000000000,92133,(-197985),(-325765),(-424910),(-442250),(-431860),(-419619),(-431117),(-436444),(-414666),(-309194),1000000000,1000000000,1000000000,1000000000] (s.val*17+t.val)
def half(s:SumAxis)(j:Axis):ℤ:=atI #[557746,380612,309886,345500,384165,345500,310874,513281,741678,373426,237252,166526,202140,240805,202140,167514,328961,516398,230066,134852,64126,99740,138405,99740,65114,185601,332078,127666,73412,2686,38300,76965,38300,3674,83201,188718,56257,19951,(-17794),17820,56485,17820,(-16806),21761,86318,(-5183),(-529),2686,38300,76965,38300,3674,1281,24878,(-25663),19951,64126,99740,138405,99740,65114,21761,4398,(-5183),81391,166526,202140,240805,202140,167514,83201,24878,31275,182960,298170,338524,377478,338565,300831,184801,40609,(-11851),80560,154810,195164,234118,195205,157471,82401,(-1426),(-32331),19120,52410,92764,131718,92805,55071,20961,(-21906),(-11851),(-1360),(-9030),31324,70278,31365,(-6369),481,(-1426),49589,19120,(-29510),10844,49798,10885,(-26849),20961,60014,151989,44545,(-9030),31324,70278,31365,(-6369),67802,135767,295349,105985,52410,92764,131718,92805,55071,129242,238167,479669,208385,154810,195164,234118,195205,157471,231642,381527,704949,351745,298170,338524,377478,338565,300831,375002,565847] (s.val*9+j.val)
def piece:Book:=⟨5120,0,0,(-531932),fee0,fee1,fee2,pair,half⟩
def rowCheck(a:Cell):Bool:=(List.finRange 81).all fun b=>decide ((allowed a=true ∧ allowed b=true) → pair (plus (row a) (row b)) (plus (col a) (col b)) ≤ fee0 a+fee1 b)
def thirdCheck(r:SumAxis):Bool:=(List.finRange 81).all fun c=>decide (allowed c=true → half r (col c) ≤ fee2 c+5120*(0+both r+x c)^2)
def finalCheck(r:SumAxis):Bool:=(List.finRange 17).all fun h=>(List.finRange 9).all fun j=>decide ((-531932) ≤ pair r h+half r j+5120*(0+both h+single j)^2)
theorem attained:allowed 67=true ∧ allowed 27=true ∧ allowed 26=true ∧ trueValue piece 67 27 26=(-531932):=by decide +kernel
end GenuineDivisor25
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open Finset
def chargedWage(i s:Cell):ℤ:=(if i=24 then fee0 s else 0)+(if i=49 then fee1 s else 0)+(if i=74 then fee2 s else 0)
theorem allPrintedFees(q:Board):(∑i,chargedWage i (q i))=fee0 (q 24)+fee1 (q 49)+fee2 (q 74):=by
 classical
 simp [chargedWage,Finset.sum_add_distrib]
theorem exactPrintedDonors:labels 25={24,49,74}:=by decide +kernel
theorem actualOriginalBank(q:Board):bank 256 (fun _=>chargedWage) q 25=trueValue piece (q 24) (q 49) (q 74):=by
 have T:(Nat.totient 25:ℤ)=20:=by decide +kernel
 unfold bank scatter
 rw [allPrintedFees,exactPrintedDonors,T]
 have e0:(24:Cell)∉({49,74}:Finset Cell):=by decide
 have e1:(49:Cell)∉({74}:Finset Cell):=by decide
 simp only [Finset.sum_insert e0,Finset.sum_insert e1,Finset.sum_singleton]
 norm_num [trueValue,piece] <;> ring
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open PackedRows DelacorteNinePackedPrices
def rightRadix(r:Axis):ℕ:=(#[32666337878924806129875334866173191023839760917172803665078113776109952268381992443129728,60737245308567013205088071287199118858774248487778265245778887341879783051942597439360,57015743141027602265984462047315225029902135136660874687279165054757508096047158471771,57494711097343250233960533900482746377042774511763209261556018492319416269484945401765,57867646847775111237359053613351202090012809011404905159717815706538847699787593916358,57740242201378584335901666431782901908319186282392013872474117495240539149467144515879,57871470765250661459054425190078209509991069917372831905711752173061507447302825791609,32666337878924362378643133023338746878224332933307714609290812959491711239605228675217137,32666337882720608760416834185274664459614537994701458190195606409491316663645511007285120] : Array ℕ)[r.val]?.getD 0
def targetLine0:Array ℕ:=#[105089357892368207568404824527625176499882382513537216044404901910757619494727408145152,104637216647721225723236898686315383267982131707484863999399172406254277165464791012096,104314555043483453737210583462894420576478269856538657712258895349775785348737598831968,105207721492293141999494798204404824436828090501562921803307690986262609812257058127756,108248625549846101227404918114252529371825518070552416785129646003853993625789891308146,112102808778289731847472817268576449705188497237297888637551953383457170747357603944795,120842328800667239400063247260742671453834171998139019938632350935185583094555055855602,29761345944146025711145554801306806325356013383312247882927042131069289225995766721795188,29761345947596634478638409591107921909222622603461031433910582479660154233147395524663401]
def targetLine1:Array ℕ:=#[102715090198140657554337920380815271754921629517217939817366813457735992248667767034624,102392428594001373488668840999695215133956472230216226661579384997956085802870842577664,102843947340399087608086880513105095198095840615359663308391223522812610523538877047696,102521285736266515490740158602772070552060122102755609928670405975510503367851006905974,103128399407824337823862230459485497940428862998902620605588933516282558629357997578672,106145026032746143462851798312059394360955750982579446658006294495652781226244625963687,109999209261186947817786809992480585347753548699981638157623714192892963931402565637929,120938015677621210695064527499313686734958259414171495444100720419061887523566742973346,29761345944146036850564130012187178216345910575684387902059801608489238871345042543665033]
def targetLine2:Array ℕ:=#[103578436015539259037248364137601239260853018359003841165721342533405967585342834332416,102682779573706235276197750005927689615494801401282645829332988052519693786111666620985,102204434115932188853214548986661607053130106176728877932925981262089838221948205019543,102742984049255973636247922954335527239422696070252789645691780522797036997011087604945,102333291258189338632996696952520020286396921168366956610761803906852850802642398772680,102940404929737029202482859754117733926210673963041115422071879134137353134870684288192,105957031554658834841471248114167281558877116064925249460767227844009674028353102057155,110094896138363924889898374822180819913880982455272981167593572351514368507845165768388,121252051234337662823890931288883739360973952548152410142455183977709133343576940695886]
def targetLine3:Array ℕ:=#[102792694982711203144386176267301451245189056138146093774745521991225189838422042727168,102430371345811691645556326750202982957510863089221032506442090144532760637399237024226,102889537928114734756741609971664887302968006866918085780624828610343768869227032005453,102620796531425658573498808282447479513473435566267979680452983100434662201358030251539,102953092037404053482293776594313391269528395093616359968393804909254086246442105891922,102630430433257601953044389615279565135300859589341736152530246548999463338229504456462,103110228386857210382972720926352822651592033380535264022273651848760410994638801138866,106373393970148004773801043053066232709179565813492593032636482910178602510187406608941,112466673839290768572121261471718207988169035461387455567459259044287628175961616607683]
def targetLine4:Array ℕ:=#[102211281596968910873932838811537974380741007324844781727589079163864283931191597826187,102896741122376504319006004832631245045750797287458664798951866179862916187003469231000,103355907704801525444236113151627840321039847630700842891186181299596159413969520726769,103099764487421469263069596095340216464449587574920971238180213555130173847862705971549,103419461814092310790901172878843665972098631030131093314521743768993751954288113166421,103096800209944392640553263642172212469967330438793287810564342212732719734995643855448,102442435955208908602487504354979430886116261098671443558815131040579169598243276667817,103526590802304724825224382039684368779151415544337701632427704928683890749423782007076,108745171671074848456019080365320316144124515772293076012442133601956523983970206260517]
def targetLine5:Array ℕ:=#[102677651373534531051690494768204162172185781592757195150670940158432266971371521051481,102512570760442798726106740316617391716489359413369897528147700537984157081424400530236,102971737342768803947386723916124514018538796860534483212330163905749365458370636863976,103472700237698582760720917082707917377325204402445220007918727146749139751356924735440,103035291452147728045761945569862094668239315463777686569220847913439420846990475717714,102712629847911671143702608139490310334025554212798232842352547676025845406193893583481,102908805731796683386020449853002314763192462925675005410024189087734991944572523050162,102858798370656423044727638499983634419531969082377136024574027612327803681679816836464,105934740187966080372219308081180159274480455371972291654563739513683495525597477919386]
def targetLine6:Array ℕ:=#[102293481011595014188380174876490042144670036157466861657818006169778770740960772343385,103260339398631813226298461858385628709675235197604433414009318560776404303791288284806,103755047668128452272854959817299458469150903282847701154713890651085135851344197096177,103345295591507023922307811489571673096613228878256628162079786384529199135543434469876,103818601777405492791674681482125735062334517353891894804823430436099769174886198877814,103474152733764563650778325691452008848893613440187392882532922806592595066436866866138,102524635369897338137327083608084174754502897308680985172129298783106497449157178238678,103325168147244197828276111036859818247062992967151753207353302431899872178638469528657,105459210793960846199662988582125418041292230279504952552639469185864845904641392945146]
def targetLine7:Array ℕ:=#[102745503685144452886293407139318394604204799538898802132633556846906296308297215902115,102624501878264484899002878266573523217511448396679043062610213157085818881594057079612,102956293457087718159609569867154367587558575331728294473074449080359727443412696483093,102633631852941207965518237413131262662873275724142576132837226097272481005306572491313,103422781804820658140199300915403035924056207793474044186752379592320399920496398105051,103605381297956205433352211730344464140030381758907854905845838342596065243730757859644,103307945695185211751661713159487063163960484343700467192022537505114056859777687156158,102940997785347388971356352968358734709417763550685291981589982264809494060936377711216,105938178749857640985273840917035150899044195307559679017052096397499403536335478514571]
def targetLine8:Array ℕ:=#[105271008816431024101253983227699868072050759499354179386379480713234925093779435567556,102913163219996696580062071683209132874889544223981452033216519167910743275088851037536,102434817762052428936074106142432093339126606672997290018431162329996078287077577671585,102927984607088896958718131034300604963458148547258698262253680782905300203141925756156,102445637374872489197922744699933898497189612949964016037561311270836692695075651886173,103170788575843527908345525483623647098928273598430649811798937706988857426826057014561,104091344948731749357692780457124257385370535890385551920953996740187508043998412709265,103419965741380106749504393002374852726259223745766230997069208558959484588043577655834,106311114500235237008003909241504511231577409956213240405105748225544098406311306604633]
def targetLine9:Array ℕ:=#[103008049741986054161486130485097112366769288618751617185971533224310981072158260071205,102850142680413308707872926918477652485416727219451437395450914569832812495038500364122,103136906884243065906360262326478840322008816170445858659116524219199181841691221225123,102852869815714026924593092006120131205961776492134733494124695610925117750607491679400,103344347022606964503000943369123998176316986750972710592557562923297678204614433113452,102861999790390360042437306873413551698382406019026515108074421869881616960251227325916,103340612032977588500741577748363258297711966968444940563985063916529035600436292551485,103714525994925019960195349593510243776689128589775517272130615289480649660997611874702,106183709853986780172687553757501428635591851333688734993057439559987936436553587688996]
def targetLine10:Array ℕ:=#[102479430138218014151247784848056798654040457607059488840780102503390615832560932350583,103505870502692549205671236099587262982266611478652405588730974590437635613881141624840,103822218195955246031053144851932924815028227361905980056686775307597463871270893696583,103331837771735325763425143651136629611708634567992616107171077474475605972834374189042,103823314978604241813673391387922241103124153025359824437775562376678136901097542205622,103340967746387637353106958418280319591879067723865016981571511534077457100541024076070,102672819601330753341355224908961898935573745101171074507409522807695776620024056599465,103665496845254057316620561788482799887370308680823100631064195386468708374895752713489,106314938418218793720517585766346875247677580755855919239265883515982969564827330330747]
def targetLine11:Array ℕ:=#[102945799914821642246138718524837260737178881759907993961772595854987906767977706830815,102916038568885947673231120001016940812077169053733045296290434059292204566547845668698,103224026999519466105801444427640244413926675971511904444015448394665253343933918149950,103586884206429941490406680766504758574048255355676276626383223466169940654790850965456,103246051581307214255491450322214416016908245320466594381102813689742761842160822458470,103088144519669537172255200168042715296316717785611493666489360406419523887474532497735,103139189377933818943916868002450582752054689003349150829210434652884528552722025487181,103796725409546071196322041445033039511518606286256815134355473828715826313945280738403,107049249236688290715078898481155160383016375138277087412641483929951420901897102753264]
def targetLine12:Array ℕ:=#[102561629552912330875717269182217335087984119830038411056171330649458155277724891467854,103382408345473722456778432328624783438052535547012451858393126820472462796634881069438,103690396776206256793298620749040039032244729708756081864195123061193174315189123987015,103577368875759068382374901856336515703065472958376063056280570265973061916657022470516,103712421357938604625074465756418122048551285933587771623427394843097009283146481748536,103554514296356327859757454011927526655795524636733127037365262525690997529564090272424,102755019016000113351031709590324580526842568617711177175719207445519292821443347571268,104580035734773944478802532080140551727846449695360118734020942360409445003075287076213,110550298088143560988206965531669943291830271010863365336813361387212142829725914811216]
def targetLine13:Array ℕ:=#[102975887331305061283516266341158348811634639890085009812637175041094426554163936212678,102998237983533950228840826211003696497189090486441693013436377146133585908248402632842,103306226414173535296448525264266317633165132882577796828587565972484803463375834376299,103669083621084010681054467852401114319163169782628051961151994260534282654643184265414,103328250995961283446139237408110853980259249725538247059389997499538438713875331618918,103170343934323606362902987253939153259667731762145560802486058442923577191891840854522,103538329341227986633500673257105520839762096624950746480613739427875799063861700926285,107615455878967835475715955154329776488853772596270458054027509304083631785442723300990,29761345944144485900477611195628144215689228519513720323731179448313647954445662938268135]
def targetLine14:Array ℕ:=#[104045754361032276451603307790420518990894037162928943275849634676738441554681462133927,103157271470700598698861096134599941347212427098451324456614518071384154055391495882498,102666891046340417691097022128405022637334911555171905037635800456610515528063068305271,103158368253209333741328941365988009140311097376168100271081878559449256867455315542098,102676021020992729280762508396344186741576387638143085922660898820219511000156412886963,103465170972853589601660655658865027506296753223470130706290073401007525297420307333239,106573749485365010691386082595784418764760949711159788183811281965757337288623850307815,29761345944144364629892550747151061111892930677141966345317986116530218208472304274712805,29761345947596634478638216215799272754126035668534218581856413830455024637844061343289059]
def targetLine15:Array ℕ:=#[103227228419203072118278932341896984904340412527202967472640365578174873002161890382592,103082215964698395278575359063215039277343869497081768712847998567782568216920577683913,103249253000931696457885509925894597904594087611756779828045630176153914627939733382180,103091345939353143184722158219029884699998991680974855756997089076096581730426494038272,103880495891251773312498719857654403398612885706586863982550815423875796726133659351515,106989074403763194402228543778796886442885138546691355824422555639556781694421403236668,29761345944144412980076588817147909169520493630729369422581782302562994379077376030351826,29761345947596634478638221844501507937571405500010062601133831289661656532304099645127280,29761345947596634479040113321274423629099129622644559125747262616072395398509736773362438]
def targetLine16:Array ℕ:=#[106132427853744596260579081853512631724015554040015850699335732540726292923320364421888,105791595228621869025663851409221525163971072892073308995156369068832984435271453364992,105633688166984191942427601255049824443379456415574207563018842296161929838273513812197,106279248517534838799635544846343258537173154433300100682577898876475112940169907012511,109405731266035774639114616261977756684769293125282052568680545559334420518514854465659,29761345944144694315962955550059684765085259122047546406737634498456438731618469004348722,29761345947596634478638254596309260786746042800387397708474096469664071642183139379792246,29761345947596634479040113321274427441911369584479956218882350263005233089202412901003788,29761345947596634479040113321321209954707151144624963523740365939780278525234198863061469]
def boardWin(r:SumAxis)(c:Axis):ℕ:=((#[targetLine0,targetLine1,targetLine2,targetLine3,targetLine4,targetLine5,targetLine6,targetLine7,targetLine8,targetLine9,targetLine10,targetLine11,targetLine12,targetLine13,targetLine14,targetLine15,targetLine16]:Array (Array ℕ))[r.val]?.getD #[])[c.val]?.getD 0
def residualLine0:Array ℕ:=#[254795259404495291216937527055318436077325985715317294799035972173341898074530985184256,127438906412611619654337514694975635888316649901133226802485349206114423775412577799168,127420996850171627128237354226100276631917171261683620041639503740427578250648192583899,127425937119662002219172963711267140471929453503789775053350703274898170033799632831525,127429665045975367396713426737764581171257275749215356145519872396761405776472571203259,127427345614635488303367433584277167296335299346155642856694122374530703875246952715598,127429358891687822164696168381713527625948380902463269951273018761000477459965095098784,254804415084989765402318232844700042466066753792311574861007689644869487003528886510798,254794549860228604787525911710509493208701597719710440122744482905227566878818507957564]
def residualLine1:Array ℕ:=#[127425811571377097800730762455417187956764257424985747374157180434526196854378638730199,68952799647748446370109104191897342368900606398269774736705972916851600995508413399,53281498292280939582479994882411507323309905678510518313637203034579624646251030905,56138436513670758957649089446667459948766726751708118047655537929615748375245067546,55773459849783094683506770659084013866308207579208853055590098420981151421556011909,56776450925443670325486093153866853644643773692247312701419643933186907123961249090,54368091258889536615301866462458361318109248096050346525937633566336734832829587786,127433673738442887249565974058087591502715184495038232191749151014944115122484118356748,127432546184733772188525466383128380888208856975428415206173808988563461025115990968695]
def residualLine2:Array ℕ:=#[127394885009631887839813365941545049082278687688580205296769702093114414021573484493731,35002095907809737329818871797834823703062346086278064923481169999446598031378584947,22963076600148738045407129257944289086735875635584386800507893769552415262964270151,22157858414744894747612870500643333328118934935464600768698277136833493895668229595,21792881749904277238863933228902436449316995733747780449738828803309683775809738328,22795872826338414630343401158080797171381003848015385001437233455619953033725796546,20248678443759246278584036765217019464473405240083406579418392401183261091120219915,127400190718951194652121840353008658466596273019285684653520220481002856492132701879135,127402227763042969840277342423543366992002130784324917546556332643719793782411456951650]
def residualLine3:Array ℕ:=#[127379506662257805114554248271300240170030693557886762657550225132839464371776757098592,24373076865180660215060997434250774000712303412646855269797215020177637027454490998,8969949989753620072131431863143328554189082583751668027409162780640593124125648886,11318213561786183807147794412391004880369025614487933189954486861509902584160287230,10904025259019706915121962757035919629130141863698510850155401262195465682514179797,8949570584243551359468113038149514820879334373887854208519274519750423729536072131,9959856559270123503413508993765847861932837107150777614034247244451692547582011121,127389561699908674466231628396956103280969150031041044091193561986937433397343295841580,127388411914121197053399569843923845521920364625202437704116481275889447997375054547696]
def residualLine4:Array ℕ:=#[127365689192247852398494347408451967084477613125055406428837638661120237105053386685457,20062600551074342236552918314919584944166384438205807364339125198792176976224505043,8631373919882454898718863537991286939027764097419638548675150677581578056583161238,8081245706949984133422475389043087842642932882710397300454965960672666982262305366,7716269042097908647118122380352301772467826315022470742299102254086689990276869748,8719260117843462040952004698619139452827806379203992961497921725046681452119391192,6172065736060259154346372143188571073674033202865714928265437934876567778600462598,127384540144374561789497049521631733023678444492252161630157536664513987297164363215897,127388357144462087825899487855712547501058698168362750663010855344733371936257749486118]
def residualLine5:Array ℕ:=#[127354122720451983527757665170303826390402207273655362278333492727993513773355444093659,11767834238819360062980876082641158371805167405806810080283157216763768581821530511,9748767582207499760546021431708381516670834701614326214591181920872660298178319441,12830574039617854356050863722457675235000798512749406147388922861404036281520987469,12465597374777236847077381967442083306901017116772351024725706915748349244583549476,13468588451211374238576635321281000006219199392282373090548778507866970877612602212,11006501254189308314345309730034795187450248724876366718254580843419434933224030549,127387315796545764098470660434913222066089764482397683739460451920315703428432531778155,127389013454025135956500429150404853606249514020704704087509722818505439731175361036053]
def residualLine6:Array ℕ:=#[127331862501839994477304091668479500608346513406486343015443013202533348277870178604285,8590962478526433122175554072982653845550757078580253505175701090259830823313528262,9843601305506381186488354502864635064661353314303811177806534624689609065323764487,22834894760691881473347126524958304061674354203435727313847679336073473377316302946,26900239222160218917477561995597038377077300267512572026211394327822023859426746764,24580807882108042713848616531967855936431668179237949375337947203917534398987303396,26594084934128063303345813834985135733976544221049873166302018123003096604004755218,127400356185846181023940924403595407271535740057400618761313355220541823107284173373090,127397296062170387348913354402725652496709199516165991219207077910070505425460784336734]
def residualLine7:Array ℕ:=#[11582784004486821679891835765337084697228811131548737741806807900721825867029003393063,6185420566699517290510940605068056522496897552481392035834444093884825849,27818817867644576640632784352945543809280355556303976593159841958195943674409863858,44226904294352035458021928327298734523738497936080475631335859464058649626620172947,56804009444597763630975493964125484059967646405882218515633167291356975713657260989,58914899230080980630727244650322657211114500377481311525575067969163118137659861202,57605753866656689563625905578280142497306965944846989068031894672497344185297752387,127435928326212728283651066251940195619068059498778781790076777394627916094483989100956,127434057387292294088701774882654956903305463310726581526112099622633536920034339269249]
def residualLine8:Array ℕ:=#[138950507087476662464664336745881993491783306497435227760027109951180385366455081256599,11584879639369184214899375411862510645130519025061000393283493501263367391773473734519,127351959290719837260689242510065156976062278567186502298443660599331582900157560588941,127388148139751750979277631760854165589956615666660474108453768879968418072929953623394,127404142037873193232464939803686792509682516097628105222202723432720660512787815477793,127414622611453959653221549854060477966822209421566521583795635547670060192059268515341,127416992759725277522514554539711531899131762923613414697825288503332526985807329220607,254791943698017998761122998990396276339888287980329699416689598154895054336381282779878,254790486947401043324856751451761872877826667910423788866863808163103913843355518774951]
def residualLine9:Array ℕ:=#[254804533887676891873433933299251195291653184854762499301615238348822526190990033062912,127435533968012229914444046527965893567911073749408279422774191100393562332870933384192,127424066151081182774508165572252479820717360127550646868072368929731960576885250099419,127428208265699813157678785470786702208389708414649610843264212038957019037138150561434,127427843289035919184777351110963865900667821717789490466700023824252760032437268300781,127428846280111625160969315692026546634313872766634405283395632137468515034980089780814,127427593178119497009532774733917902467503735092744313306404575389721682800978383240790,254794549830570429929919121591299058766441029209939597266749656935510627804538706865325,254803389544113240159505435537292551201436154345336271569861462253138711037012045485019]
def residualLine10:Array ℕ:=#[127393975231186538422165088971034150642349017066202338997488612269144378423008082037255,27213572606401482487733559314722339960793899577966623070341716519988113304110191310,13662424406369070991412212998700705380254856687376656391338346282830697895980695552,13711636047746612347426766247898947642322379188260274421946894136018818522253730196,16669081799392308433964882407259354620747651500891646329338247174667470749395194385,13250436156210289587010439342171266327182618441982402270568163553798716282942629928,16246788046136613479077209872145400795747301645767360768053913315735326368733446852,127391941111549115087617237526484640342591869971832369073801000172365946357271308236568,127392187315191066628744054549909035059880598221637505263533264191606942670147086941613]
def residualLine11:Array ℕ:=#[127381161447005079208655469080180189878938481039030832574429361963085169198436640031921,18032070472748776481331035230356876979522102675525778311186904113156682313511253674,818765865922702312046335592778334014909298011618425866355582348244221809091680719,867977506347290433454270357819125480633400483284488570070121376543129269195279733,3825423258766548269492531951575053402787114797145005383330333555296295051847564959,267942899559494780962951185031679728849008726500749078023419246841020933921085175,3900688112923511565613846333314119932138059033705109293097876232672474410004792357,127382759609416792234899783908439728201640446013869356700937498324380474892959462042641,127380017103441438575265060311354025671550056946313055354935289098149957692786950142366]
def residualLine12:Array ℕ:=#[127380553306951559117430069669608848086378620756853108485801318468422440973557333777090,14059822851462644397413801627798173589465070119600180563728633440785596299290471527,2072977260939723296768262709649149186548879313252252389461366622201577472,4571705999070763678194865802936307109142339996127154151969647300517560320,5780670887975707623886028194775205818924595616052834935967501872275679662,4179357895150887205822765268798201089475241138279734406650188515000715499,3292548059512311564760354073001191447504831284971667992079842483790115745216593920,127378964639484128433911369792612448988701169615242783979523287416866669844047677477805,127379258086295792104420565122913759762447703782884648468971047118473057063317026235536]
def residualLine13:Array ℕ:=#[127380285479849936472400594107029215008338872982227002411854957526702918039450948867712,17763895994075152173033749842344242991101895981603125044091769439589107176593060456,805681359720450536246920813118456688721200803106317382849879590486656965148672185,854893000133580680099439841209358963072135908801273847368003245723397553125326848,3812338751864254518492115824053763843521822172575708328128630243126285539704075300,254858393453166495116266894943599497337541533525152411608073198937589690864243553,2313641737883307779213995288329045173597436844424180915151668162206541511129044814,127382952519037502879360320320940849078856301302751431912376758633812456308875217492804,127379441964134249101058964501594430280961420373194597910962904033823256908814240312004]
def residualLine14:Array ℕ:=#[127366901419630338025229574776768041574880529121468827377694945958990901897538147852172,13791995749056732037413619707166330682762322860021775834052200952892455899790177651,465715785044855761428021117638037195096422707369289353828236761230292746009313280,514927425469443882611411399404133611522682984775117253839008177397323289033965568,3472373177888701718669458417820617510930571459878051581223887295958841446799245312,4238750657667916452894816725131113329759767325641616377492723327089770496,1742151755377620540923080698934783264170253342111324233934939260899566064,127378519534693207544963814327604260177161134511367609299999670507854536370274431001731,127379725770544150153715293018843998260977178374301049679029256380860530773550674605143]
def residualLine15:Array ℕ:=#[127354217554173090969918037471314526234593291843912325344880680818112147484879872996107,4379835775401485092623969334465748469769974243435784558109868904458929767168768881,963042809164754507992300476281830260787111168780134281129308483649254942037774941,5442575575898297582279607983702252920716098906239862016167010837220523004110309040,5077598911831241823209456184650637680160173017558151626855371239758930068407092680,6080589987223377275936437113988321510674541596657797534531368904825910098103641349,3533395605204948854909605779251450383927491037829798955856939707804143212774307183,127377295149141504809006007596481202231859837139599620955457867914667351589660087448596,127380227729251984778342336473502298000428602011951234666629537287690511336198622021367]
def residualLine16:Array ℕ:=#[127323271539363210276817030666388749829429311210088455011512948740695169954709213801496,1237631041241965290891043217648972558425407875413120935024376054,5285227947136334135317568799353321633637905183579720249082287750111152744,12991293460796161750246771808926006680108511776822531090551015438203331417110331067,17056637922264499194557316159700747031345071948014536362054723642452370365849158288,14737206582212322990685760713978636350507030052667936021223477091768014238166146320,16750483634212528019520685980735105992748999148205850304241345431344986971359542851,127391701421925871868248897308267201946532603000892424284947851858867830940792411888913,127390550825593978302431121048271778007123804567371348561060798552137412423221624679980]
def residualLine17:Array ℕ:=#[11584010705880400394633815262105549855066223889024811546446175230854796870588764354164,6384007533956057898253718655350965245700333611140546180894045618136745135,19780762616875495250854867806984745343692200755884577208227121685535679253406247189,36188849043582954068319782676393353414118673396898573979855661799600836691230191869,48623877300334495269488626714656377753901703534907847834329584275443412487419456425,49983739595024479425723095992030714096424698119088683980694466683891624060159258538,48625382593674328975562125581616147924439191096976516119276486630577197068614865771,127423990509188812427887982578518918242165269310987484664901774780270301832313553038613,127424488213246261369512830703793846046464442125620247488633100258432114411648979652569]
def residualLine18:Array ℕ:=#[127398076934365630854522534623598032860417772385052231686509740359146776166780942528688,35518760209914281696927365474676645881426297289986013812716405743056077440544780464,23252788407122433996056823128621446347778720425162422591537809835920998556321710080,23302000048493666724779335342566826970418065238424929050023582493484711435401539708,26259445800184763361302710069825127816558820282932658007193703235682610502959246749,23996057831428726787991535587501365039390638930128403132848882234831794325931803572,14643414988290258115732971873498657048174192387015476752202796407935020320757476069,127400305005743194022880714909438696648345749517580108478472296399466883381064798273532,127402369955728437633354438946077567902530588654838516235000300831350721459145936181561]
def residualLine19:Array ℕ:=#[127382220365660175765278731246394561234069168586374884970982165708189822989434566339716,17578860235473920892683597668597132145997077579681886307960555210547240671722380507,1219985455429231377207710037517787202068736116777937925547397931541822160871882752,4591619512340133093902698233659882525020050102792192855612738332013191967975437222,3127428545143234691507048833149361431544723243475861058404462237587334026259099773,5113494458441673446803602989443899933078898984548541672602138745505361936729013544,4498522667348758526358498506779834800691005432753367979820766179874615273805851222,127381566603521393834831843513502880108391869445034308256320373070851736056420286734036,127379005196374030797608514195677135100690119690254734032405975069821197960837485164213]
def residualLine20:Array ℕ:=#[127386783847690549694443810859145424040504389411897465028146095931966748018208435937296,18480185859054187384799857097903030197144141328944557706062827459717224349301900890,2121311078056544634717350982666234456872379836823053996755661355822592672281967505,5492945135741008100912484613203850723552135824066453832689860896398476034896343012,3889919452519075056941697511238044249703735953015109788944754114386098441706090236,6512378689255206704822376285840888485962278797507192120731137846198969742468894265,9062004699052540980387017297095963265759669894761897039403954378159610726428192511,127383141375935792416524331411783098989477820792134879249645483013578507538824618470005,127380464408282293380029011893643450617967305840851912454832219764589782940186219551584]
def residualLine21:Array ℕ:=#[127394386177312120605523909618247824039524298366482706445463265476843375244955843025989,29235997238061505497709237506851661301849979645042026217587313049932681924039668483,12827910819138003364349837008000677189141273603847920487440509680247423465232118932,13242099125612173883411652990473527925506213987013059130040177826067995616952328555,15196553799995981335145626236987832199618915457156616913828884823193578784413591400,17478815878701049867984876730486662411295038189940765884340919646314923839308566668,16841612009245783155988894174775452736449258409356190689820862413352874576271498515,127393956936033002988843852216047791782785433615847639378745868849450605222116322434015,127392085997112658004357851563873580513302630102453333783404917135111640162718083946788]
def residualLine22:Array ℕ:=#[127399828868675036219573116002341371258552642268144275443677075858245021989787885935853,31780296816012085046602870902203004907629107061165518020632185653801206221727084131,15421422035002984318964949050016319975984178203072908072128604176844407672580206395,18793056091998863787514497069642413200959906140230225575563218536070013239121045128,17190030409572896208697441805109816054865331700772581920604469018324213915017440389,18238527777375152356024953824815665764094719548959332540859990727574583559961338497,22568109782923334878525858382176692518288021717570177276739324761982573358551834449,127395879432091763091755838030607463450925857281957154874471173010203648301568276831418,127394008493171605775458581149489272549791264143859665378073727942643190291982451988991]
def residualLine23:Array ℕ:=#[127393869513009885763734542986063857300144216098351115556586191233474981930745571040492,29452875821204454568831085064386539313917732293849952110765486541201434237075712670,13094001040206811818524034465875048524348128607468213597754552825174925642976832559,16465635097891275284738953521073220768282058755954030947813419305559161380704202584,14947716600226444668296205220724987182572306825428658953792955913535939785730954776,13937430621101960629235692935073655189345469297126867086974590515959573544219847191,16147670018495964779066978903251744723034633662169027018806142520719226992253330820,127394175783081532108709213661714695384841528686392028104656680300957578758539199112001,127392304844161374792412000475501683051813084957341915525770649992943524207010929418374]
def residualLine24:Array ℕ:=#[127372546747150328544261371852681778346109555868889044156110791654897926311302759895324,18039596959422380787013881413651960557940539909775387838609311734998303122914437933,6111043304733692989810748040794796011873663683447549160625308956376032047863439633,6160254945931842860897468278524869115843779468148721793987656720737156692122313554,9117700697309098758183242872440120146447854246841279963225461912247033246555089231,5560220338662785200386195164023653052670296225301003501262959461206684185904851912,3012678580891256292878764770815427600069381048695273277546302804912353067720041287,127382767135903464760807875633363616752471284443196727683057503961258937227876956791827,127385375729747542258846818714276660693358949437586798338303433550459779543364977953846]
def residualLine25:Array ℕ:=#[127354507150188598931239086768616059882999715877728511541458606051965276731363535503825,3416792969214726295259169300193019165545690239887356088558581596827564823907817064,3303429226879166093523869840305016419284415582508171653755069353783462988,4479532770036972301346582481080298536067618263859303876685867219826825882484380490,4114556105969916542033820699935755055319282568105615797416428195585366279537595530,5117547181342236434098529593012628730530744200931252197146223281143756837410088908,3759190178930187604869730784320462341874182206752800115029105101787933092964482932,127379430471059130156965761462360602079235525938482095774836264083802234543792879451768,127379622020833510889238198312183671156880320585350052233100501682275120472502922513284]
def residualLine26:Array ℕ:=#[127331309594615956385016376664595460426646210954499588938285456771388652574193516576504,1778439843549172094248985991919724105160063887341564151175874474071615107,7063667789523646083380006856350332782386494245948399133047492774772027388,12849216569080414620849362158424719540659404593778651123096308970712786150923382225,16163533539755519221642625100376623083272105377552399531022998905603894248399411346,13794890561777483634711438316282460944256090892727953786316945598270885081534115426,12850721862844193488526470158425548256575647044839215843087607622153742760974336230,127390170303132386670292042587005058908858198651474020738182701371214831450367103127955,127389657721211552520853621435170951445194440867144170697714551495316322469710811959243]
def residualLine27:Array ℕ:=#[127390083690651056086729682905414038124939816688299282379636839119460360165640845147006,26727361623594806139086060658040458063536645529845670420458740811106753401907613171,10368486843543807996318131991708251480180126379320610465922808336476927143863910400,13740120900500110262998378755748240670846923097211222445766916440497543791383707722,13431187607729194134245997938002045093768447943999879832983902966089624139092491553,3068258787962840325217217850319741135521493938174675569049743885174267958597260897,12420554248795216031593734320358725504586255392870790563415715328280851137140106322,127391307381446132361683985762530935535991875582447697245699708432642984057488980192120,127389485654164562070502084787710567634359443928519804549811684605949410244333472436895]
def residualLine28:Array ℕ:=#[127381535687036841163810926704317634485078660590007746325280262161676743417188305626239,14086455032127041405724514276612672792099782640229258902647221655619665322740665033,1050002667615712250929061592477180909055232662455947419690856923897495992720687104,5684019478690284228748348160105947476522498645156568191294355630966439936,3940520594967578678545632049620453861729829417188091520916052225655280066172580715,2315262827246778621330311193276792762311428402680639944846606406005951227928515240,3074048387220465868209905094218059424979304265838641559671279462025614808911446016,127377334518451950963823548578840178608025679739282683116253561563862352647496812053962,127379638579101345778246015146727565757645237306323303483770304090759374680727516995335]
def residualLine29:Array ℕ:=#[127393813701222725825540215185628241878432744510525784510855182636261894125427136646601,26364469217058749900406377103062615349840283129049889150673687415881160395402249765,13328016853320982495111069853322644410524175152505722573586181824263504620893092873,12139179475364255081297154788138526281201816954837261552515062404073844607664930378,16716093388085507173736627227318937717550065998922256145863253662329612433163961415,18255433421254956312531051864894416530316949633464683181247996940271671241802356508,16025509363923442797870025255738435813867508135185149061599424524777821774494681964,127390170418922517941481218498687795620605802746648637052856624460966918351406797941312,127392507132942038288930340486164749057387297152773983730015756235580868803495655087064]
def residualLine30:Array ℕ:=#[127415525528503740423666058391544971446958680458599014238584243682992717049557293640716,48027084860147488642972688636177995503339286653207014858895096880913457743771627714,32033186745199428290544063738373259033708363072584587088473059894540490758368304938,34401829724848441372434909021669251652347106216111027894935754253488791505791658064,38638546479538630349832953179745649064112935148488089127009596603053033085422860340,36991056633455478501066754250354843422236647905191236049201466116072401647064889034,37797085363141295130324655028212166542710441605077537379521821537482971621617872496,127412748023654889845822991994425706453362357118007190640646858392629383040494081563038,127411751778177810886608225710562490255596793673221578014051124042770635422649816605263]
def residualLine31:Array ℕ:=#[127420529136265574964196950180893310164318814003791160601865456124368546109716767914595,53079904259896430579585956631181012044536609028454873921750760149470977812906573408,40043451895470079176645063770529518063516473001824625012163669376503044242323879742,38854614518309317227984880542778609261947940235749864379878907220579962498182365284,41857566562096693819871186227062026171267034283529527261696236456273228667862490400,45176862591016991205601874410743456958429828989428094114287497236662636291132083199,42178889605785359024308625540871208437488525490615904582993551062486586935359128130,127417129827897721577905719735994385863605345577189545106793836768932893705620236463472,127419384792701471967721190984375135363363028412613799316469196121899942880032715116111]
def residualLine32:Array ℕ:=#[127415505264888070135198165585710551989011008211831404496941884063704430494301944191911,48056032882403059558132232702098030878806142240409640433671347246285652353130848349,35019580518665292152856710877018615916744208425107891370708508594476348953734685975,33915850326265667166570834613452070675560498167965402399362032564275844938723528448,34860019023126303572069115992378305882423366839256522794105474693142375221948647871,36059972443892422585130185586876799449082023741586404842648953443883446494661228347,37778790212857177456671447303161432639065512733048595754795480264901200476109057490,127412729728504793396338126252661854655913071973479354715477053457681711777218541541632,127413717348892598341777026092179487768893281708664377047528001897798820143171601045870]
def residualLine33:Array ℕ:=#[127393206140130374932745525337780319835915638038423766573123351436363289094086680882426,30187229251016812058595901997520204026938696292825616450165650842548489656915420675,13828354470792731058192181354972689924912948113739222670506293474716075164050762197,17199988527435192585634827985669629300043064565814663862418086028048669298445628155,15596962844773999472396573941830729406355212743867299662017391103451216762531617844,12039135110374585428118927174942907986723790104549291555012661193138303469025904066,15484297138876700884510374672585225929428288514184814609242688031321400712764702568,127394914768195047734102121447157334723119543472700674168463460562663028844471488042356,127393093040913481837391558892146618538958647886205473315280690190633030060818335762015]
def residualLine34:Array ℕ:=#[127366435703847541332462516586264254726944940650288565512327532003729821597149122657896,11928553656960602504410280647643110277067510563349453826279811044630768324283840369,2271914707387256154921951766834248444136775707435801478508985715861225472,49211643470064578231366410559096630611954421765970650840349816090243692876530793,3006657394827504914854868968213537505913122254184519312131952428091530775485251179,638014415787570948855853785841775150226052797293789346726760994717124855718742050,1916151251142164266964385115367245334239877342234108079321957990135758848,127377013426988390418702247005661739019062612081998615034214759991983073014970880998133,127376500845067087516671036232506380078089867295359891014054458972066398273989581591602]
def residualLine35:Array ℕ:=#[127354649227083904637907751327106531732910998943032011147468237477645587513411571512361,3558869864520432963999498685720286432797085804624459831642529885340798357557461191,5114948923834773880487411911110293652229050295768734590812552596585283629,3728505281055259154784908859221003798249036109385681726369411887526378274023403031,3314316979062344012412515739704408859322727824154148243225166106636265631894334119,1359862303501168729457331208167900204611776513553132416707754876500541136013651770,2370148278972256474368026959642253877724217204337768030593886853336471176644491457,127378679443570231642214614866697240346516416622670906426170732296385692618791055500514,127375811071593700351344378051943078207546867685931426612163555519818920680456522522620]
def residualLine36:Array ℕ:=#[127390309485224102851461503279427993713747314104192515787056334420795544641202037999859,22860253219382420429009048351719039821325119137377609106596705578796481589279833637,9823800854916491824198854235481441805996051891480654673419108550623559099676098560,9929055867410781325603345454516934573443618411652195083310082438038357027346972672,1520581723629547961133359031412197815286370605419903080937730883565897371587969024,9862591207834038530739659127771586217320624597403740192015629072653898374809911296,12440123111099795124526266243189389776099387913833308602580714771515327161152045056,127387440273041623039121293282994527044446117923782359311322845173508806642276346467600,127388940968175698773916754477174866757907051190514417712460375460338398544792248121648]
def residualLine37:Array ℕ:=#[127381817524983063365175619294417227945943379154920898128207397243966349655409404547520,17690715393882603131097539323149986717702139038511698729239096492509152724670106140,232626310528679487368321079143566762756989888790683541683102627712473225792326573,4587335205077444317380540936797360808906913502839159440116574023896115240960557633,4916532113341764704724013745031266909578218687924620125608935730689682927452719166,4665031696687566814833391272292937605215587088370343857145535532690764333114746789,2616206467346675711566643923094479277405458366817931825308188317176019455517402697,127381742144328835025312701203382187185199413215203856997950339000645063180956924521839,127379920417047388588125555422103421986926235689805790871715448994753848110806694228954]
def residualLine38:Array ℕ:=#[127395804514613446525251510761448684746132859231282232603746928731032009970990758266563,31677705025039324956489151789002307850910657401075319174639442698273981861534646220,14080781225660366671184795843540602515592435239619291740546618145890782711182951326,19071883443646824393781140319502702296466725957087169356568796765969268116644072644,22565678152801393977134358621655748309323315791222508653515347570354223450018694745,19325468118841995325703115638820171625843366830230696650578701900841791807390117048,17161082383365104950446167975718349489268041605285713719876106727140543874195424358,127396319673614978987578236147024377342573212637527051089487296166771956124233754747879,127394497946332758988641594294150237888053520281452586073129140242682601579188485120877]
def residualLine39:Array ℕ:=#[127419804277786245413646162895278287585764577057179912288799532371679925240975989358648,52720022446627920404007967970540381952313667694676743033908551951433940635871572421,38680579004854702614408372373558787364956546874415617427349541178188702246171393148,43331484064810097221963288568416873121248417480175561682097370889575661405764685705,43638448894712065817755883303603634679461836436471620865851047929037926492142941407,43434191647769997310243567707781361832905122673645644312883330096429914291375021716,42075834645447158944305486010116641724041235337361860854492269572488205598340760220,127417901466380461734908207193718606000260927980348167932867046205144605716024777980214,127417938665298857610172715240557754837604307930842992749252564406242763859403690416161]
def residualLine40:Array ℕ:=#[127426180137597927974782376470722738962987409747393045044962512458922700995555071883896,62053328008832190489709275452145001663757145461801678057723585407614728629774726779,44456404210249197669558651344116505656192748731939351012417118119498107748509679922,47873544559301779891601829065181610910037884453101896916908434717014091498151895319,53147295264207197721891310913440608897290385358593376031061503023846395646157715126,49139036302347680403827845669888764409318574397068908616479483595651764115063856904,47780679300212510226633535028244412648665062357601224101595069850217105234443240208,127426857521316056435220772774980699468708798087578274132385242708248131407917624070616,127425035794034269251267745249597740479773240888470684766922122363638171391651875379349]
def residualLine41:Array ℕ:=#[127419941028243606025649614745158616550231117125392449313044028194837175361047344132982,55814218655198825354612920923594667926422725672534445985863573443247724293233507157,38302402041376969496836603779750535479243151451604390601495392280853681141098817231,39660759043502811532491757195458459030632061796278394018912821771542929004286026935,42815167140254050990111620454534519797380424898201188329018108048726896801734834419,43523698932590920724882665797139557020333406426951101357876561615726068607861760409,42165341930455750547732050060673773365829303434860334354406907416694867784796292513,127419974839530354231165299881150012442648489228416301365013643632964668362008557974520,127418153112248134232228578691987049767225697872199326375580823524231373203656521751334]
def residualLine42:Array ℕ:=#[127399138632030709342090050951717142677705415262836007082511279344102367047352570861093,31689400025815828199920928664652696260757048752307570736418203992416299504991739164,18652947661036058855873134415072048429891301240595445515308291413555354502263072723,17464110283640071372791752408014836880729491092030964337581583850780619546311152693,15860737225225777773072899305704582661187774652305868492138661466910602777541665923,18295613277100008092694130429667304636861765599229113663080615051075117845959561272,21416789039199652251699781819257794898466386047321580791570858066940784039184949022,127396416938969727290719805218380247167040020989348539426217088771467807128656734846450,127397917634103993605378271778898902338931566599353622054274246777091566125001676664714]
def residualLine43:Array ℕ:=#[127379377785662627678144440965887859529069944949943842247554126030803877546193442698470,16358874783269557457691638985195903217079221920016451440080238495637430230305620122,3045476457045308360555460874861063933858079970463081701025149070197393044,3371634059668122423825682954991590094688273439659511654428671674849153732768203711,2957445756613308902385461437197394939090910182361693950585287767917644337737921590,1309145366114004067901555544640408937201595256595504062804561598503895296834035235,2013277058516882460400975844256035955935868182573774209602813886413174712081322482,127378322572349307515607858194260602651285641271340268452657590079400603562001484093720,127375262796049735693659287964842295567642997449839883204474757489240333805538715482261]
def residualLine44:Array ℕ:=#[127367328808233815134188898049390121751553438938536351928392636520362180399476008780317,12679581149740217259007022174946409689119680479343400861560942325533820360322139304,4258296618466716273402414370262558972712465879139914490054106900636726307,7530587106251195190667507775862292360863815418669656070986711838469747676,7954532267854804323708566321241047249855711853714052367293883867325292335,6797734875995283701503324027322980477928069584312111090111231732635228869,3985731557636702343942409737504822206099840998722889006625601781548285888,127373953505239547975866067879161485827070406075263038725599834397870718791717717485763,127360277562821369475673172772056407699613999911017275175406396245457179170554999165938]
def residualLine45:Array ℕ:=#[127390900835424922154326729106088376275873183113703243951713345028719483179259095289741,26774025835786792832192609562196210515221580552733879284965648949191923414777091213,10471194426858851462106659900954116076673283109117853281834917704413182205324432926,2476908588342823727793545514631067663042076976268444302136553511763440129527519559,12773372748532434741958639275568023265166037167845193674776259227294337657485688839,14340618675170306198975030017306230856914293021562484202053271672137184268506919446,13031473311622161137136625673484878598422265151691600196590098793586721818203389952,127391354045657791431111265811425530148361805721680168699942408671054043752604807221769,127389735880869364576238227687900856889525349524127330673232569720962622593299911697440]
def residualLine46:Array ℕ:=#[127381214595573490717554039967733653520239492674016387827684267359597983993792916751141,12666149265467361020584447079704632941915058962053694501509582991068980939324508123,612771738593894979106226057080839782069118612314603986921349255059083817369206784,1356156952123420996606570902096434227266465470782947695087698323675369083823458598,3059111211454343551274742093935672122993540070821583688186105652119347014221713229,5485567311237778371057617828152903886556893773060685182586019961303465984,2816642572902527853766916734991316821650096985199073172363865894631403897212633088,127377816792503549625845289127027931674850922761383551645545762145434281462017684517972,127379317487637863336090209332120201561791113392919046215222541964989305642702198545879]
def residualLine47:Array ℕ:=#[127393595317342373400736262013864940143895399790081809903181923437523479669322045178533,24908036318325009561231355509535971217449102015740757752628830228978136816979020188,13491052114889236412337259105220483792327528769421068955629303716863083085316609107,17399035129309011625847349444155218149710160276939291275249841883070755998653321489,16113279771334733418974900125897208666319917515540391533875003740001220880760970800,12938608059229957906947736089115790562714084827883130719884335312281390772245374957,15787903996772451476132294042615776718148117011251619761576763741255193566306746440,127390788053926645987718158432740181878500905950733205302011709125082765776791739297207,127392288749061685864126356581711342322799357581184731391824267085935799685009798050850]
def residualLine48:Array ℕ:=#[127412063229243349344716538257359309882355738636788881052472046186001320705651111271877,46933428576906694037212359352385820425749050064006808870285392485957133906696629153,35176247215439857773276834666966318976045056705979186712011517065150553929166389311,35897400350607031999226301438934768878784517335658128918439181466435536595506735294,37647597779650083936272779507690063232317509772425064627033271160270420919475042611,35278954800699360433564481436345747156423114973429003285354137382310130051119877962,34795291241642547338860768049676098764799296245838188572180441338585862912059145918,127411654367372131957782036806460530492410629436537081703565986927867609134561673759634,127411296136306555959989074020573557125697151497761303571935700708202518640915362768079]
def residualLine49:Array ℕ:=#[127420181296828725036690931563205875070476619959343455489065456368275161184597062400380,51494015805472610981054636687904107126423096708980044024948118244926230361082890072,38503069733102962331607373528691625174272368466355023516417729710248674973601573070,44191008743273585792053727413732311506050911045229385653244785378903696701569483158,42137204457399188918549055834758034218168806283297830500224573477151961695211851944,39768561478636133604584528819434086490484786781117868102052086477698720639270332095,42536108200408669540118347676730135622107248263393889659972093259771245756953210465,127417536258130715020765758813865476702989000238952223222805140034080676357761906696967,127419036953265322082190331600200608593234582253873696957520260554211678272370085662056]
def residualLine50:Array ℕ:=#[127415157425451920249667143210312364168329847694766738755424001207493134489308473206613,46555251613428960919640590758577568540035654641195582044431243588622112801624053236,31505522194132572083805303294007904885428701022082019048826967947117821527687730541,35074118596149017171582038589865653996703105797387696381606241586124506905098628306,37737105064471007350911877597048258419745793525730521672026502679566575235961781304,35368462085707952036991045486902878798211183070927476785268775226516792237575410255,36868664391535043595953455481082541152360544313971620718777869158648508895839140224,127411868814321408579837900257889825422032019377893415329894246045856218478814505094807,127413369509456448456246166708004960998764834951707873928375195777634238890253653272532]
def residualLine51:Array ℕ:=#[127394203341602860926111493334182272578297756433871787754259336785152929523087174775827,30076532013411723877719237522749463124258220455462511043025089831950244729731645935,12479608214593505523147414635414664369100546343110463452276677136981970636656193506,11290423461444417553585433569886098494084871576768250629507742114934671447848797017,15679754189303768317765458358426387669848568723284408062011503225542083041002919374,17790643974775527340000893374337281964422681708664597307213672987389167058907403971,16481498611231776749500908840167647177466721271485556007003954772413734110959349361,127394804070957591626586635460930528375371462521072986882672450245827037858726603345394,127391744294658019804638245340392333213679173965989342695469602349460299545757802007928]
def residualLine52:Array ℕ:=#[127380485684371676757752533139764794274308384491742270898196644286270616415101571436026,13036452366783243862160506730211364623533867851499408731825346733885800586748745497,1983658957450440444369906637365213393513274002769231575516266112196023765,4194051066167090963357399826293891809598339321599835030407474297127831925,306154289679866676241978735377981024494283083425061695380916387436621780960172578,5454859931971182661314012076198048546691053958891095421327319020886556672,2174104020822979982501620477392887965988845681150729319675928744791375872,127373762100914695817250920742135900093137199256262022296106606424590271300552724942182,127361905020634257079855739088063380370203836493361655161327991460886064855921976265964]
def residualLine53:Array ℕ:=#[127381175457850267084947452478904359724351181619237277257506265613712905805803033961836,17405519480115731417185870592873261689692031826033204528642803135307758988634085388,997433061965791033479908629860767889295901250396987655150839584046824789343574358,1411621367654941825240389799683514779200697812771767112869223242176714398161209298,3366076042483264877939662842055839685372337240437037105029089491436958788207372840,2355790063043376422810865110815329428523671505896530636151794153932746661799526706,4534231672636620833199739832914360824438528511535671402184159032470774543,127363145934798449266658409505299827168678958386375093676926385804419509666140454632487,11539725472047656511365231833628420411863917779159380402176773503161394771353859751455]
def residualLine54:Array ℕ:=#[127404390034863035842300623976990095542363319444132593882463636713254588659838322206972,36996846229438468040811724918910980582138680784364738465304199267691585274155085234,12594473969500209435008169652310344962511610687727763072584129942848304061234639468,23305126434955026079330135450028988909161612552687395467897823020201919169154899029,26826827037578017980905319856344763700999574605997598256736642991487662304912356644,24507395697401987782296699138843815475477039273414436367985396858918617679287923997,26520672749499868697820463795730078310349932063494649388076337503533870900393803776,127401724385173166549003450331842762375776343924307075321286525672842977839866200457216,127397545246746350754234860596065943526366119132526460125078054060100609671985462221486]
def residualLine55:Array ℕ:=#[127379779931588535828676960127009134083338617313621178332540658055835095189460039629311,16636196836992929745755603576567822836138907366826124030868039356966958983369864521,971495629100224891765507541305830075340390261506901326012683293389705112700583936,3088638193696353076590550769926756315593506534928420341785077983656400623060928848,1983981663712697281112380711626269220842576550256642688221465040565970094878908611,3790338254501772686871302701880372247309262186186544204236572498592771855467172562,2481192891077481619788091899661723348071362846142229851907220422401052410441105408,127380803765237484727043376288563637166590712184178055498136975325408290361365657311084,127380182570335928344866552866113081147890529238923192595636655319178005509877810489731]
def residualLine56:Array ℕ:=#[127380404282533419387604873056206460303852103562998790688024178529945287761527301125077,17896941105314181566252657392202349084349523847857881231977220691054374440924250545,5396837698311725908272306850859496235736291391588537138576053725068508217137430528,4525270645602653331556729569383175096872090303572520419875202943821690679207170120,3305053609482998264088359197179324193355963815508171867446342042544757095427801285,5144063570397606696502700776999714381759488536164383025850697217499977714168269615,3834918206199753879923418379406809236006758519721178550255426943168783374102868344,127382157490553333165466789558922272809836908578767665966971101673227067819862863799756,127384654923992033818662379440799029796831074095489885092664082329092864053702359568207]
def residualLine57:Array ℕ:=#[127392136105432674715876857164256065717604833819581587309988171437551813547236762303129,29288566846538446723195337160703748812497360318946569834695779388888633904517599836,13601633560283390077654363052394611509240956984837945628101738657980077433734413420,15766019294591647644857713157931594207299991094987764359369815713637679337664811018,15351830991626044586708208751164845331495302495584615279252489462120284994045873377,13857881455941346355234278990815600972840976305281522682790720164377435679664238180,14407662292359367739804896306510987690160552858128150950869575077558929763780899858,127390871308438876905125510101991243177279132803878768717928871640843333564388172086072,127392866320003102955592936354050620583626106618784601945402223072085939848573286063163]
def residualLine58:Array ℕ:=#[127393840680779537261775876968001469894712252453333034290375236673609741793508419958263,29759377482498180236703402432314945417469259185796151871504502332945904766224177810,19039230071246572825659315437078044543251937800882947595309852869407387357068555499,17399614090637381582311515894885455599895874712334275464963628329478369930673014566,16985425787859446712905782544139075072301561409747225328352948856468025399467721725,18742686533004097511669385027755528236893515429310969002984882384521968341829696942,17433541169239059678704430121343088675275942379743415422425191589585302781285231406,127395756113515939656281945208028180535223308147097635848745833997151452345660166374264,127398303916514067675057903882525004434497724266098888860339160920008618928191158113466]
def residualLine59:Array ℕ:=#[127391994954875920956022157952055485261475755081778603703008628744621153191460051594475,25854868231955134296596362180973130478515662254877022017822686237530566831400808329,13015378212549348512882656596553292383794203066395132937580254744343713071688173695,16092552986136544322369367640517585151362932468120841250674503199608498982513416974,15678364683358609453007329194949772729918028212910708625478583273001612508863272933,16168281012557815875199522815449839117036881993242574675699603951114746991806099749,14859135648359963058540904129033713068185151834289397125440149032842939344974102294,127393181707995493374645475345815874846103450915445166694214678166241728479054824457788,127392030069534707085079208091722645435555662748997447998869753795024830926696651925582]
def residualLine60:Array ℕ:=#[127386284552201213607366831189391716424247448705077535586988867178325567718865281106987,17597271177725956122533064094439158149658565060570421402916982888481111417491191107,3154637281480642148633005068647026330440642167126342734240273091560262219,4803519036279193675817538973954982588936765150339682622304091206670402264676474857,8868863497736073142611767654443444083600584335312784129068068494960382807317186462,6549432157564437415341566746594213329614116435421464945570277025966367684048228699,8562709209852898193870697741795934595099352498525904885288936464748714734194272694,127382324810122374611424148568775306329205260987211300416290729325528875530036095112997,127370467729842380146990151653926962264918162745516847578801312042331972190408975493658]
def residualLine61:Array ℕ:=#[127381723733390863960013492302354595635018725796372782095667664769812959408788513898066,17596923801394942219055933658811709689924676010182842943406871912471540959246712883,1188837382183103456282143297521615672857490462480341849215770235169210007054988644,1909179972934124696513903106323885215583923409689947245670838954021075070849419578,3557480364694238396801900696837483467377395072548851770742825514354668835512030680,2547194384785597348883481644345495901541727029134365609714386158684696384095946727,3235921520375822702584961632837531586770929309442449813438290626531560999,127364964796934890719303862160201770795001924958482822493139115771540096974266485062550,11530080106804978999450486436377119527965670735889738837533706211221534192471481913790]
def residualLine62:Array ℕ:=#[127396708966624213077104396800462642973391935897112658182802720241550303859276476949864,29210522981393703830964536089688012248907300632408847934026495256924591722471975383,13216624865660623751234576379233171932816233230996060978723173782860942194166077924,15585267845754152434090721458387185183513914332044213993557027393943904164174331747,16529436542299384423520717391724242126754954797096619786241539582882588562502712621,13163360507162354536576256740429056564115136652926339778337343577115418757853057305,7006000463743720111897478481648598465184601467459844978599148300338963211,11553401414468306780349234040012196277969058181045890025326135829151349381784446259948,11553401417156570871075976051526826313565505328134109387751075833524668868690443550335]
def residualLine63:Array ℕ:=#[127435761354024093440654123133759566087996072957163714797320583441719348324092750597011,60268624539485749158593276083022985033813421162464703932661589652386709525115687794,54571190583518334931424801000464041774467559063636769914953577597546785495912414956,58507079491406532463156857443561504910831562790329855726466384930655246211631962852,58142102827215622709107030390638123885398733657339606099276946324529098110743757213,59145093902685618487860578673844790753241118984707541236079813715125769156528733839,58039511032280909734885025625718081290724547489891326408801517438727960556837435241,127430682249817558650144963281420604788182949945505694828808618190127224920946801377280,127433879646436164154501541147628008130756589252250446846491777308957434763516120021558]
def residualLine64:Array ℕ:=#[127394092528573146542414235209760568214601970433449010363766420638699958046414335099989,27337470140584404670518811315363754498539450439078023066363499894262459188951355953,13046526283758301983853413663707093532796702748711975669114189452335615562188168466,12356058059039851818532115642188294782571814437423081038224563871067902613968238510,16116869325814047668849831297019965009128206272945894815801478855537600899292729469,13797437985761871464996404121121720142859799470189302580184053525327299278945759162,15810715038097727829979179689938156456990057063705684139524526895374830668664012800,127392011397348634880831823748811087694059257301605261480247492806095955107451519369216,127392304612577503068052821033943116966867309275913034230805704158218801709498373918152]
def residualLine65:Array ℕ:=#[127381676142841750024882518967994727030453418720306789164931078156198345354761265627991,18085682210078136334812315043441710262173021945906702842475206490241155182764344523,806028735946832886606296881687801917312956894103119710752650576800798507710551716,5092383449294798546265639358322872079421654180997777037346582503893273162,3793464641992112326267933790663596746816102999670777600963939738744699647369968500,1474033301166374372918435019391095634032865520515295242080596210394923131983664076,3487310354228396901179154467098089306424122030063196937199210878452182055246643450,127382806621005022585275437027915560632603039828548701021238468152175113544165444589670,127380531799278109391492070226584711103163019461241612052925427387270318812099540575304]
def residualLine66:Array ℕ:=#[127381020991200097528767974094251438779508016723142496361804167376419922246646885383580,14243700689173039232706817733187174862127853903774619602371552946895356821387733713,2059065928419726958446570354191024050136871920617924870359419588194598912,4358668500427094588461509822912377124116605863174585980664742824537751552,460505144659090713511958492689832664347757133406425528274624209364790034892343363,4449226961312359434705623414636826223540775913065405868527701943688101888,154350856895375288412144024278806075098513505784456165339840018460559002581336064,127378971239633214960934506387655361768724522518208036382246979556691931971458397490924,127379233075204625735346942253015129181686757381169281721369630736453005616722603939533]
def residualLine67:Array ℕ:=#[127379858207040716854468777701489020790702826555716953144235816343243878795255280176822,18047702404795814168007312083841422485976768427426821964419911038221944491410091060,2764392053169071661371246336624841375090583421051981366099387927891017728,5251662813920210347406554153556569745886416307115289254911760976647815168,3711715426381434057242606495600574518238229965043072243309030309408600443746017393,1392284085988511087507435215508538989590149452763240779461266260453352707880648704,3405561138617718632142792027186978609111790432258787377142440206478618021263839524,127382775241348839272586769458095716434185978099229930497578757648494510328822957756495,127378070291045095217664204725128178896599725241242986758168421331815014281144154836662]
def residualLine68:Array ℕ:=#[127377260758893788957620661582862864788416971158694492330369024470945153062707144036293,13330911649713738947221574868502482979617233601397323293580256709847875592716938208,1878703885217845032189188541190099039335465193652800032919122366418649088,4365974646012678623403064464271236457508215591130867468134953472730595328,2444371009550301512763665908480698051479796437432993902913695672690984480409649152,124939668724563559334830848384976035597558815767538469366167500400594658256748544,2138216721786586087663851440067102142352758688247948832876553093444356802609152000,127377808455473093831700064588918543247897014782036947952096240467307411932715138797563,127364043237353730313798183873582348172159904432043672299874283146175692541623987720133]
def residualLine69:Array ℕ:=#[127381505233717423674508811237280876545371867839327634735521704454319046262644104379201,12817605318182922778032512925127924948223834692891838290712031422687090963458986862,1213037929885248300878968870172315262517709549003312332868074762923680999451667101,5692570696607333397830069587442465101707570407359296862306039413036379122054468987,5327594032420818115118662344170801547810808707060889940370055470485260523521738232,6330585108081393756877576965692926846265537307453051996800641655249025398346879074,3783390726531717928550026904044314527916608281830676676513399103534063134749767339,127368748187658630788673221103627405806543268556383796537795384401337495851778332325769,11529794331928297030118949647433420247269679160027999206387141533529059356873027882797]
def residualLine70:Array ℕ:=#[127395081508807329038266207207532087911013459600460338718850185653598339334955976626227,27583065163447766613707114760855349653759949008023099760792769178918670649070438537,11895321332776556982448433689380031990490517991445138744226132765576996575741337072,13957810029801876312893303316675318586810031327686926291972106687733307920366038455,14901978725878355709533677928760898221064069483865352392505474858506231993686181510,11344498367700794744255802613320767985329366578789638208945465259241244060800892629,5284203469136719017347594425906229736444315312891155370058150135256442142,11541937187087466018794428986764401883692102196939779358315769880482360496610955471151,11541937189774782683075290550135825444831302558920619133894441690173986810622098264115]
def residualLine71:Array ℕ:=#[254791943698021465567624277216762490679274060247116479196945580525640834167587482467189,127424859442681063054654820954642093371615336713810453291995075421424652184704462106279,127410819999239734352466186658840969797660038530947713878596887569903541607537346827703,127412178356241544790085773526811088542947805613086149167412246069454303009515637298858,127410766734882392880643387859824370924585255501141571799665903680974978736235723870550,127396593088405608641433785106822159750535758455491117783471738109122443883602888873303,11573685207572838032260670005627299543094657474333426320604686461679352339521498218002,138950507087473195658166080008713635134993554811218064381637914751483536954698197686158,138950507117131370509493227854874750284872947787790768504287190450352463928066925214714]
def residualLine72:Array ℕ:=#[254794549830573896736420399817665273105826801476726377047005639306256407635744906552636,127437762039393259889303505040172771695224823148722935994992729511459449378360988816347,127425289841879725855963746655735591571155191288485841514391220613660364299939584831844,127425339053520800151839853700719449878474284501026234147786705162416060869418658716486,127428296499272255268063166042667234112542216592553194995185069837333100436989179920120,127426180630425222674173420273245427807112669513595666502474503467802684046214167718369,127422514073916429025524893107945155507076384347873073118148592508875339229038633708370,254802533347747128065060138965724264405952473844414243834440039913136414199878654530417,254791184942112828913669849550318964225648043079345035419592962581433100332629223705600]
def residualLine73:Array ℕ:=#[127436977170958940192549580340552674737566175262555707054059196208095838381026475335410,71595869877444656973188640491075609257800048960727888666745114911793204044997684472,54497315231303975936376901589279223301579296685651427622833784198331951959654222117,58672314803343377416851489280892581872661730194557124423084686544624367824940803357,58307338139276321657556855769571904206483029591393444449029068740856962729330060058,59310329214984292885769414964708744553582779722197548125081468856885911943727410543,59201716231450056829008562990699275227339460525356457507322116441624411161084814921,127436316808672411779228673839694434104337841624629547906673821753995336141478641541626,127425733325579564435763943133555155079019597535403588610170528418173815773992603515218]
def residualLine74:Array ℕ:=#[127405252338551933946279546234435103534441967610069490161098632934003890490994983213931,36882327853133209941613913863407158754475079113073459971708595348331800965214957673,19668212700856529632811974647707408989489130334604428028932016676684045824274146720,23875865643021464139941981928887054722508402928236434471572166739904880547712932339,23510888978180846631151276822192120809814871648673864374250630737998000557062854923,24513880054614984022641779896219518515175620695509488186081172152036677305004931144,27523895411337783338294232249523054883280763475750425761622481832856261849704925326,127402070950896518124733595422490379081745710585965080156056870002358926658054503088729,127392756780686068338810769479699906742967415031730533097194473358584880919415567904295]
def residualLine75:Array ℕ:=#[127391845698873621111287944448315175142134479360096238852384655862893734382202074136263,26511640961837705093931055130492070283910064337987986707700452075080111614166538011,10103554542715076794447981880229422546635553448180154237235408053191895713386158252,10978247988280704637689717821239433732596975130852856925009433643714660503702840344,12472197524055961330048912427832791682975750420580119571362022829320468937234825877,11616262399874224520378480643726378376406930240111521940348383725234743820807156900,14123855882122421107867303179650334097320371203966561296260468782864378711125359722,127391207568665626730698971160111123303362005423961630599027199933974803152246033986100,127378754853876695024234596097619480877834319129447180469422117118545029770991062898724]
def residualLine76:Array ℕ:=#[127391722032921399639483314745861585700425134534285473436189359528073676188270711765930,22583973294698784478750203029173056933150141328524079650789815659435298352478229147,6175886875763824368010900834930777544086005735532346123831418416054132264111494188,10301790602158801241490169019906486253293707628071885082699146832373689311171786694,9936813937750998716313791404392017924735333315384965880413190309861338100042645013,10939805013752321124178931842390861577226466832168234594806291001868021238104932680,14000189929902486020200176815761310225582211891443058070693867674057954474300897613,127386117116838251966276303435419929328941779543700918017268645836425427035066200155549,127364534195812227128448435492257950375910277989811845257754698714867835399524068624268]
def residualLine77:Array ℕ:=#[127391411131162823271469319810191101489077030359710758512580635603853739352270977601528,26989862290318803517589777944845727295970759244083536485506364434692265689964848957,10581775871383843406894170655782016013056032698468720469962726737714557659153262798,13440335181833375903802029977641337944790634351776381804419542304093306246794406903,13075358516992758394931988582123183128998102929703838632433821658245812949377733303,14078349593426895786490792800125713268722795339471971112656133997270992918409233606,13439293050662752340286109183442852094874254949775087650292416595396791265440927131,127376495952143392769617073385418953332660214094752918134036623380894542528444992027470,11539164459373542847477228899695850231757936034648662410402536946031447896577419632615]
def residualLine78:Array ℕ:=#[127400028031069780629104479097835421945901837621927513323074425074205219193504608381832,37333106456813521737599251370523868873499030879011679121379334803337450185886598620,25404552802113375963059911207516431506693027773580097237795594321256609171365868107,25453764443192066310505376001026456297322307746664573338533597740528208152795227633,28411210194837762396823084287126148795866742546649647656525991451734869552356595483,24853729836660201431725317851797940510487306058314994452950675646001325113438580595,13509231474687883117790973480000425597328690421883968846094046264121336191523186987,11551377252956447659742187508857720422626189483862505336046139463886549969556920921784,11551377255644142059835378721319544641025920115168895602673658973063466248613083201443]
def residualLine79:Array ℕ:=#[254801780467585307818407617348352223905529488150482945016004275632436574504533193481446,127435002366529967175886632364870806120523586253561753936992507213281114497105149916530,127420656768805570264345586793617823819913909902934208158127231482071077269312651085514,127422015125806911949372384040266691087892689982763769467250438837603672910965933318850,127420412100124719508851664958615828524857044986058286665328440635530850819557784256977,127408057315785675032439775658646175755330591341753229064549098252387649143456918903337,11573685207573785458706462505298071037668276745218167220826249345884109712367119980308,138950507087473195658165992060241200155109927296995425695013209441006601154648964951041,138950507117131370509493227854874631134490435212269756259412590258964390149351530818804]
def residualLine80:Array ℕ:=#[254790486917746335273751239558917652774951871667439725791124964564132754600281917370023,127425357117080337138672878960706586733653941018672373259731574929869525689760087627996,127410307387660725345420975387796427891735712236847020982133911724288093552601254566752,127409309954606838641608746592846491961717688166575826497410243323170591996901303228725,127397090762806039522843702633508858354868280827124965393477639558844500040793204458486,11573172595996641028533817315940318551460149338504561652727299838147389914536492900032,11573685180602927265380621897931495136430536111650802827034800496335732752147694416150,138950507087473195651886437735664315842612379278019925648292364480635524853787124122475,138950507117131370509493227853412677609622243512607374745915598814466944684346204208419]
def residual(a:Cell)(r:Axis):ℕ:=((#[residualLine0,residualLine1,residualLine2,residualLine3,residualLine4,residualLine5,residualLine6,residualLine7,residualLine8,residualLine9,residualLine10,residualLine11,residualLine12,residualLine13,residualLine14,residualLine15,residualLine16,residualLine17,residualLine18,residualLine19,residualLine20,residualLine21,residualLine22,residualLine23,residualLine24,residualLine25,residualLine26,residualLine27,residualLine28,residualLine29,residualLine30,residualLine31,residualLine32,residualLine33,residualLine34,residualLine35,residualLine36,residualLine37,residualLine38,residualLine39,residualLine40,residualLine41,residualLine42,residualLine43,residualLine44,residualLine45,residualLine46,residualLine47,residualLine48,residualLine49,residualLine50,residualLine51,residualLine52,residualLine53,residualLine54,residualLine55,residualLine56,residualLine57,residualLine58,residualLine59,residualLine60,residualLine61,residualLine62,residualLine63,residualLine64,residualLine65,residualLine66,residualLine67,residualLine68,residualLine69,residualLine70,residualLine71,residualLine72,residualLine73,residualLine74,residualLine75,residualLine76,residualLine77,residualLine78,residualLine79,residualLine80]:Array (Array ℕ))[a.val]?.getD #[])[r.val]?.getD 0
def lanes:Certificate:=⟨rightRadix,boardWin,residual⟩
def paidStripe(r:Axis):Bool:=(List.finRange 9).all fun c=>(List.finRange 9).all fun rb=>decide (check allowed piece lanes (chair r c) rb)
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open PackedRows DelacorteNinePackedPrices
theorem leftSafe:∀a,shifted allowed piece.aa a<4294967296 ∧ 0≤2000000+piece.aa a:=by decide +kernel
theorem rightSafe:∀b,shifted allowed piece.bb b<4294967296 ∧ 0≤2000000+piece.bb b:=by decide +kernel
theorem targetSafe:∀r t,(4000000+piece.P r t).toNat<4294967296 ∧ 0≤4000000+piece.P r t:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open PackedRows DelacorteNinePackedPrices
theorem rightExact:∀r,lanes.right r=pack (rowFee allowed piece r) 0 9:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open PackedRows DelacorteNinePackedPrices
theorem firstWindow:∀r,lanes.win r 0=pack (fullCoefficient piece r) 0 9:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open PackedRows DelacorteNinePackedPrices
theorem everySlide:∀r j,slide piece lanes r j:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open PackedRows DelacorteNinePackedPrices
theorem windowExact:∀r c,lanes.win r c=pack (target piece r c) 0 9:=compressedWindows piece lanes firstWindow everySlide
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
theorem allPackedStripes:∀r,paidStripe r=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open PackedRows DelacorteNinePackedPrices
theorem coversAllChecks:∀a r,check allowed piece lanes a r:=rowsPay allowed piece lanes allPackedStripes
theorem rawLeft:∀a,shifted allowed fee0 a<4294967296 ∧ 0≤2000000+fee0 a:=by
 simpa only [piece] using leftSafe
theorem rawRight:∀b,shifted allowed fee1 b<4294967296 ∧ 0≤2000000+fee1 b:=by
 simpa only [piece] using rightSafe
theorem rawTarget:∀k t,(4000000+pair k t).toNat<4294967296 ∧ 0≤4000000+pair k t:=by
 simpa only [piece] using targetSafe
theorem rawBF:∀r,lanes.right r=pack (rowFee allowed (⟨5120,0,0,(-531932),fee0,fee1,fee2,pair,half⟩:Book) r) 0 9:=by
 simpa only [piece] using rightExact
theorem rawWindows:∀r c,lanes.win r c=pack (target (⟨5120,0,0,(-531932),fee0,fee1,fee2,pair,half⟩:Book) r c) 0 9:=by
 simpa only [piece] using windowExact
theorem rawChecks:∀a r,check allowed (⟨5120,0,0,(-531932),fee0,fee1,fee2,pair,half⟩:Book) lanes a r:=by
 simpa only [piece] using coversAllChecks
theorem allPair:(List.finRange 81).all rowCheck=true:=allRawFromPacked allowed 5120 0 0 (-531932) fee0 fee1 fee2 pair half lanes rawLeft rawRight rawTarget rawBF rawWindows rawChecks
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
theorem allSweepX : (List.finRange 17).all thirdCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor25
def listSweepY0:List SumAxis:=[0,1,2,3,4]
theorem holdsSweepY0: listSweepY0.all finalCheck=true:=by decide +kernel
end GenuineDivisor25
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor25
def listSweepY1:List SumAxis:=[5,6,7,8,9]
theorem holdsSweepY1: listSweepY1.all finalCheck=true:=by decide +kernel
end GenuineDivisor25
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor25
def listSweepY2:List SumAxis:=[10,11,12,13,14]
theorem holdsSweepY2: listSweepY2.all finalCheck=true:=by decide +kernel
end GenuineDivisor25
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor25
def listSweepY3:List SumAxis:=[15,16]
theorem holdsSweepY3: listSweepY3.all finalCheck=true:=by decide +kernel
end GenuineDivisor25
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
def allFourActualYRegions:=listSweepY0++listSweepY1++listSweepY2++listSweepY3
theorem allYCovered:∀r:SumAxis,r∈allFourActualYRegions:=by decide +kernel
theorem allYSound:allFourActualYRegions.all finalCheck=true:=by simp [allFourActualYRegions,holdsSweepY0,holdsSweepY1,holdsSweepY2,holdsSweepY3]
theorem allSweepY:(List.finRange 17).all finalCheck=true:=List.all_eq_true.mpr (fun k _=>List.all_eq_true.mp allYSound k (allYCovered k))
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
theorem forAnyThreeSeats(a b c:Cell)(ha:allowed a=true)(hb:allowed b=true)(hc:allowed c=true):piece.lo≤trueValue piece a b c:=by
 change (-531932) ≤ 5120*((0+x a+x b+x c)^2+(0+y a+y b+y c)^2)+fee0 a+fee1 b+fee2 c
 exact rawCertificate allowed 5120 0 0 (-531932) fee0 fee1 fee2 pair half allPair allSweepX allSweepY a b c ha hb hc
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
open ActualStrictFirstSevenPins
theorem literalSevenPinFloor(q:Board)(h:Holds q):(-531932:ℤ)≤bank 256 (fun _=>chargedWage) q 25:=by
 rw [actualOriginalBank q]
 exact forAnyThreeSeats (q 24) (q 49) (q 74) (notOnFixedChairs q h 24 (by decide +kernel)) (notOnFixedChairs q h 49 (by decide +kernel)) (notOnFixedChairs q h 74 (by decide +kernel)) 
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor25
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor27
def allowed (s:Cell):Bool:=s.val != 0 && s.val != 8 && s.val != 9 && s.val != 71 && s.val != 72 && s.val != 79 && s.val != 80
def atI (t:Array ℤ)(s:ℕ):ℤ:=t[s]?.getD 0
def fee0(s:Cell):ℤ:=atI #[0,41769,(-136583),(-173112),(-172191),(-173056),(-119240),79597,0,0,(-174458),(-166559),(-104855),(-77605),(-113939),(-158710),(-156616),86791,(-136641),(-171455),(-54080),99812,169973,103952,(-46304),(-163469),(-110413),(-174029),(-109751),91272,323583,414620,337954,105533,(-99418),(-145834),(-172582),(-80401),161434,414984,493769,416712,171599,(-64141),(-135072),(-176460),(-116735),99131,333133,419282,337254,109674,(-85446),(-124607),(-126506),(-168636),(-51131),104588,170654,108314,(-40588),(-136580),(-67157),69260,(-165166),(-154212),(-98651),(-67301),(-87002),(-137939),(-135245),0,0,83623,(-102096),(-143632),(-140642),(-136798),(-88405),0,0] s.val
def fee1(s:Cell):ℤ:=atI #[0,3530,33569,127414,180136,141429,59471,34208,0,0,105770,321421,513499,581765,519831,335522,116458,40330,50902,334979,672611,950249,1052780,949994,674437,334386,57573,138736,521905,948625,1318287,1447933,1313032,952978,522013,152860,190381,597061,1061775,1445881,1579254,1447404,1059462,595354,203148,141872,522839,947631,1306989,1435805,1316423,956038,522918,161095,55198,330523,663025,935681,1041462,948925,674508,340516,87160,24448,106993,321807,508176,577712,517044,336660,133149,0,0,33011,51789,139098,188246,144006,66470,0,0] s.val
def fee2(s:Cell):ℤ:=atI #[0,41769,(-139509),(-176037),(-174933),(-176760),(-117995),80842,0,0,(-174457),(-169485),(-107780),(-80530),(-116865),(-157745),(-155651),86792,(-138837),(-173651),(-54079),96886,167048,101698,(-48558),(-165998),(-112981),(-176819),(-112541),89193,321503,411694,335699,102740,(-102227),(-148758),(-175508),(-83250),158760,412310,488945,414458,168805,(-66950),(-137996),(-181840),(-119585),96340,330342,414231,331875,107551,(-87569),(-126745),(-126302),(-168548),(-53922),100782,166848,104373,(-42711),(-138702),(-69295),69464,(-163912),(-157624),(-102063),(-70091),(-90943),(-141880),(-138452),0,0,85365,(-105020),(-146556),(-143712),(-139723),(-91330),0,0] s.val
def pair(s t:SumAxis):ℤ:=atI #[1000000000,1000000000,45299,(-133053),(-169582),(-168661),(-169526),(-139487),(-85671),(-113641),(-138904),(-137983),(-138848),(-85032),113805,1000000000,1000000000,1000000000,1000000000,(-170928),(-163029),(-132990),(-74075),(-110409),(-155180),(-153086),(-132351),(-96253),(-132782),(-131861),(-132726),(-122408),119927,1000000000,1000000000,(-133111),(-167925),(-137886),(-121289),(-122154),(-77170),(-111984),(-159939),(-134128),(-126229),(-115539),(-114618),(-115483),(-129261),(-116286),127121,1000000000,(-170499),(-140460),(-76182),(-33455),(-63037),(-114558),(-139821),(-96311),(-142304),(-112265),(-47282),(-20032),(-56366),(-101137),(-123139),(-70083),(-85739),(-169052),(-139013),(-46832),7554,(-31153),(-113111),(-138374),(-133699),(-131542),(-101503),(-7658),30957,(-4670),(-75601),(-105896),(-105504),(-123127),(-172930),(-142891),(-83166),(-30319),(-35031),(-116989),(-142252),(-132252),(-121077),(-91038),(-12017),(-11096),(-25975),(-65136),(-90399),(-94742),(-121680),(-122976),(-165106),(-135067),(-116993),(-117858),(-67035),(-109165),(-136130),(-103011),(-49423),(-85952),(-85031),(-85896),(-102372),(-45116),(-84277),(-125558),(-119260),(-161636),(-150682),(-147743),(-148608),(-103512),(-134409),(-131715),(-128306),(-79399),(-39042),(-78468),(-103731),(-101037),(-96250),(-67034),(-81443),(-150010),(-142111),(-103572),(-140102),(-139180),(-140045),(-132168),(-70113),(-124836),(-113882),(-106586),(-102590),(-54197),(-97609),(-94915),(-23253),(-118831),(-147007),(-141447),(-133548),(-114770),(-53066),(-87037),(-139021),(-123605),(-107593),(-96639),(-103302),(-100312),(-96468),(-80366),(-77672),(-58674),(-149581),(-103630),(-138444),(-119666),(-89740),(-85896),(-70171),(-104985),(-130458),(-111680),(-58624),(-86059),(-83069),(-96999),(-43943),(-12685),(-47912),(-148134),(-141018),(-122240),(-57962),(-1906),(-30023),(-107559),(-43281),(-110624),(-112823),(-94045),(-6736),12218,(-32948),(-79364),(-1923),(-37447),(-152012),(-139571),(-120793),(-33484),15664,(-28576),(-106112),(-81382),(-100159),(-102061),(-83283),4026,53174,2329,(-68602),(-49420),20003,(-102058),(-144188),(-124671),(-64946),(-12103),(-32454),(-109990),(-112132),(-52435),(-91596),(-72818),(-11491),19859,(-18976),(-58137),(-48085),1000000000,93708,(-140718),(-135625),(-116847),(-85444),(-81600),(-113491),(-110797),(-103569),(-84791),(-15368),(-56472),(-53482),(-70110),(-2096),1000000000,1000000000,1000000000,102271,(-132155),(-121201),(-116194),(-112350),(-63957),(-104928),(-102234),(-83456),(-10483),(-20532),(-71469),(-68775),1000000000,1000000000,1000000000,1000000000,1000000000,116634,(-69085),(-110621),(-107631),(-103787),(-85009),(-36616),(-77162),(-74172),(-70328),(-21935),1000000000,1000000000,1000000000,1000000000] (s.val*17+t.val)
def half(s:SumAxis)(j:Axis):ℤ:=atI #[530264,296888,189892,148356,151200,155189,203582,322348,594257,334498,131000,60868,19332,22176,26165,74558,156460,391505,168610,1976,(-31292),(-72828),(-69984),(-65995),(-17602),27436,225617,39586,(-90184),(-86588),(-128124),(-125280),(-121291),(-72898),(-64724),96593,(-52574),(-145480),(-139192),(-146556),(-143712),(-139723),(-123448),(-120020),4433,(-108112),(-163912),(-157624),(-128124),(-125280),(-121291),(-141880),(-138452),(-53017),(-163408),(-168548),(-139192),(-83631),(-69984),(-72511),(-123448),(-138702),(-108313),(-181840),(-150116),(-83896),(-28335),3637,(-17215),(-68152),(-120270),(-126745),(-175508),(-101153),(-3597),58108,85358,49023,8143,(-92270),(-137996),(-176819),(-155219),(-95757),(-34052),(-9045),(-43137),(-84017),(-147566),(-148758),(-158387),(-173651),(-151053),(-102309),(-101205),(-103032),(-139313),(-165998),(-130326),(-120405),(-174457),(-169485),(-157605),(-156501),(-158328),(-157745),(-155651),(-94549),(-65109),(-156025),(-151053),(-176037),(-174933),(-176760),(-139313),(-137219),(-39253),27051,(-100729),(-121077),(-157605),(-156501),(-158328),(-99563),(-81923),52907,156075,(-8569),(-65781),(-102309),(-101205),(-103032),(-44267),10237,181931,321963,120455,26379,(-10149),(-9045),(-10872),47893,139261,347819,524715,286343,155403,118875,119979,118152,176917,305149,547592] (s.val*9+j.val)
def piece:Book:=⟨4608,0,0,(-278098),fee0,fee1,fee2,pair,half⟩
def rowCheck(a:Cell):Bool:=(List.finRange 81).all fun b=>decide ((allowed a=true ∧ allowed b=true) → pair (plus (row a) (row b)) (plus (col a) (col b)) ≤ fee0 a+fee1 b)
def thirdCheck(r:SumAxis):Bool:=(List.finRange 81).all fun c=>decide (allowed c=true → half r (col c) ≤ fee2 c+4608*(0+both r+x c)^2)
def finalCheck(r:SumAxis):Bool:=(List.finRange 17).all fun h=>(List.finRange 9).all fun j=>decide ((-278098) ≤ pair r h+half r j+4608*(0+both h+single j)^2)
theorem attained:allowed 44=true ∧ allowed 1=true ∧ allowed 75=true ∧ trueValue piece 44 1 75=(-278098):=by decide +kernel
end GenuineDivisor27
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open Finset
def chargedWage(i s:Cell):ℤ:=(if i=26 then fee0 s else 0)+(if i=53 then fee1 s else 0)+(if i=80 then fee2 s else 0)
theorem allPrintedFees(q:Board):(∑i,chargedWage i (q i))=fee0 (q 26)+fee1 (q 53)+fee2 (q 80):=by
 classical
 simp [chargedWage,Finset.sum_add_distrib]
theorem exactPrintedDonors:labels 27={26,53,80}:=by decide +kernel
theorem actualOriginalBank(q:Board):bank 256 (fun _=>chargedWage) q 27=trueValue piece (q 26) (q 53) (q 80):=by
 have T:(Nat.totient 27:ℤ)=18:=by decide +kernel
 unfold bank scatter
 rw [allPrintedFees,exactPrintedDonors,T]
 have e0:(26:Cell)∉({53,80}:Finset Cell):=by decide
 have e1:(53:Cell)∉({80}:Finset Cell):=by decide
 simp only [Finset.sum_insert e0,Finset.sum_insert e1,Finset.sum_singleton]
 norm_num [trueValue,piece] <;> ring
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open PackedRows DelacorteNinePackedPrices
def rightRadix(r:Axis):ℕ:=(#[32666337878924766317151591152936755277432370657630830834778862387001748982471051183075200,60481042806298406505951185802832810172954859796550865071984068048346731218173596479360,60992173173698523443387317077797707951114784802783412023997586616419303057984164154198,63816744260977974392615260128955531089950143605485576903676152659420726108422276162160,65307420122624001031945919445699085964252118211662506314584083356182335730053537688621,64060852511827637943382567574429277534824167231200885514385780950704365631405899689648,61869213953051382710083540530720155657053586272335408290779552110117437738802822994974,32666337878925107749994351411910006661618129591567904897143015619046641711972761097659392,32666337882720608760416888541962693780309971964794391305469234625274953042330100140289920] : Array ℕ)[r.val]?.getD 0
def targetLine0:Array ℕ:=#[116031573228609095223317278174662484364168606328028592324507141112423578237267187585792,115202464816387067513613482572655204072407265337133186283030211040873852946480184677120,114453599395387552915458903791202526782645466177043707521563408004362222088355500112371,114480900390932390969760370143010988944139230087773493873674086207273166920684163236163,114455259390694857925628322619760441978640842756331125954143105180918948521168093213330,116050514961737097463799919107488137980885638535876494327838278118887221932807331411499,121944595383728951183954777587748558707014905507850664228829842117251345012104300753610,29761345944146154031864561006259279557218196797624930548521629192191604869721458290124833,29761345947596634478638424529605722080243118452175193961297692375082578779255314904234585]
def targetLine1:Array ℕ:=#[114033205562395920814124045638683077838499428821780608993033666316767312130245249192704,114647848498809099278430731862955659749015689943941253359820444089553970991728535524096,115717893385226544979416341011797931030361096278070809205580901436396837940609230204240,114635072463047134233765221987770482102052788056009498912857965768722336401687733505067,114662373458553094750920955420417673397076283546964743975659158210736799121296385048962,114636732458315561706784381956168467321047468690414828832120800098954188467859822995365,114942586609160737598611148823183212340769142175853846529207828977813485743587804797367,122126068451199548883814488952343138655294878458328790681573925908318934918680641448660,29761345944146175158110113516945947625314773356510593361837551368476872687019300130304770]
def targetLine2:Array ℕ:=#[113830063626533892792602522106947404491339331547440272843364723511590963744304549843712,114595173287886324459498279796147249683795110582851847830152251611775697269643099701513,114829321566474098467636121764535658973672045515123295193564659090438930650412311279883,115146202829591765907887101566091157655645412738047201975180347327668083173681255870050,115173503825260673205406058303000512397138018154709512939349606563262459558004300394295,115147862825023140161288454340627953824254959899337348640984047865197208534211343625174,114739444673209149065614071395223955164768607198844723404120049030773238348574025833358,115124059676772272409749617084745146953088030020532559098411662218231678816304387281808,122339318573453827823111962312713121967606398742058907007244693235657131328573674264637]
def targetLine3:Array ℕ:=#[115716174104259771285956907101313065162145919995978187515778162159407294695298976699136,114352813960975196531035413917296096787120185583897909532270015436207535383394618339069,115243253274378014266937058283314648961732735184280320449587871060487169683984773473364,117169529712218255737939939990372468197333440734194214546241366308646019183242374799210,117977295326962021608653584488068234361805229933532194895747995881625526283833544836689,116900254745846804361657584622063707657574448706594014646681355429103133934606605882051,115573118073146986189147361393291998568865832596117234754153855872058513064577816283522,114920917740858232827769075949991370987532613750766059665277367118072388797856655009491,116493644802945519020674650340208184238069726898258029574897338805423948089688376185033]
def targetLine4:Array ℕ:=#[114607890038369141553328294555251041234629804179400111916374667961859863644995520805397,114671829503725406489987100988501225635800068981205969607960774821688370398111247004836,115562268817294383769172126817965070085959104230101686366046333427226543900280024132091,118344095022703884768467019118674952781180938333167055630154263414220477199379406279184,119488750773657866972324352609013118735848453128359817459143832709369931955936543188610,118432667634397109231797687942907733217956675320632533188923401193346812216018028236623,116330075971760993758521782947390700419716935406582487610653031280049935273661879242537,115432048107594429373513956366308956029276201748956118544445154392130176524719107009658,115443668075229028325540597066220380098570183348676417930242247294582219758597161287357]
def targetLine5:Array ℕ:=#[114650783133556116580063453972751853064515221185805068243232465291854995837684654221321,114982041142480739483655009646645019476742305567022066805114887628251810336321669064062,115872480456080836737119853364497827021888663160718336333161647455273780146839368686293,118214882167191720064492860338895930526785387994491185991594305790246679369247882986530,118242183163096428976831984484959176433651212218419981623642272765926368163100360479377,117801128316184528147099354954781809972369739183450030485715948485226302391957216591913,116640287610437812485733265936928717244094581243594853620608430312045759733792111280131,115891422189399679165867623403564494151511631517459968474170661151601320691878311157076,115762683618161737712270916462194470305986052107228023268201975250240614625566804083812]
def targetLine6:Array ℕ:=#[114535828452822343696073384190886029613799073301417202327985361402464052063853721890224,115517567512812663720451566687513859709504889919105565493251487382992693429742039935136,117106064531307574060842142675288319600110665922979133823278481605449567885648648111118,116023243609188519086998682211765654412876528223456345983340249572951074084553475422565,116050544604694479604161441981011947318440527320271197866595625335106084812094619467775,116024903604456946560024868516763559215648161248375835725485950538314446248255610895518,115536509246111812015965770174863671581796677870334840069429563491432142923302163972901,117233735962566130107364588971351059451856197836888692772824148494108368180818524987027,116072895257068343182354379637608540254554062972101535354810902658935508140800215807294]
def targetLine7:Array ℕ:=#[114666701303674814110385076495095700631595955488418228449794054894804398407098019028618,114767753523129873555712723086232138766132549440936578756049668132924334948829307287332,116217492712473969913774539932917079019337036091079407571055278995883913351234984776092,117413786177052436410936670383392338721102551466798989104803489500224149033820983311462,116245090136162473649497985732842046443425725192623019808729252566641859058659036415969,115496224715123425848263583657231404854167777786901418161444722077218173842713164301440,115576082350468010875868861525724103153415018480245810116819475953927967235895688131752,115717982313659139880825953778331471962308024623790971036400875310962463941287560805367,116584025623539961281874812039419863413562433824135322777288769820395254726357394589309]
def targetLine8:Array ℕ:=#[116492755519669018498395580628464563061695308280221149765365274588182858705418520873693,114870613952053746967659786105889421845794553093810487931505744438688908875651450846982,115195320907514328605812473651769019915316685012987542361953830611545643527398493969889,115411594592819446964755317172082293149232193882620791576310271490049050171061200188524,115530047121124257307762432700570746616580607622038429743446853264012918129898295059898,116964549924200176314120266195457793039035941402324200557561450571395698670853403896148,115677697782806759526615605121340541239587228345607497063972003070477294376700780144115,115757555418088714657032211941769657380360844865145052464217478746705894046319416902840,117881815949022696927633548378088556191667172812576140070882393676764733400539220145951]
def targetLine9:Array ℕ:=#[114907104207649845075606597167311773600805641469595437801636710786736592738378034395345,115381744318517227908234063030822074463683487914247832017814377329533933344090515753665,115706451274221907060288129345589422916914879406652915241041314972606519051795318890617,115508941465469119045648476947328193581454254599471248966213469082819202184415870123860,115597573362231937186323562958670356859410883419477055462870619789342108630430311467182,115711520188745485621642639052277449160973241327721429576544484651126137791179850004918,116188828149308962715072218742220803270655318323787277047052472635944532066431938573571,116268685784796293111512375498539144953515647615948793080685568752403072370007942556147,116831839221306206232496163519796097446999234347632082643428689877875015091416678999595]
def targetLine10:Array ℕ:=#[114703962271756207055810195254280699125881990938362282014246671971011059692851194151091,115260594297703073783972248138196807896222034141336759342527015369670716918537303847986,116833321359931086584896634796634014404814905060968149757797986595757393991420201331764,116020071832248379037701747130164047811078742545385720371833469610267208067570361644430,116108703728939515640835980172394891077227679913033197000965505276759705968222171540084,115695779875362425213437322460728744239039971152151182344436127255588123946969871399288,117268506937477566854617730808375023761773174235032675425464801612645309646068948661989,118195080793757943968656590076235901923791038107945903831358064187533211736692630449895,117150854764409699332588243641129450965141045691805643870140924509307989439102697802598]
def targetLine11:Array ℕ:=#[115291897068239969665614321049019113389908001847186578080228284076157557749929215706714,115226712606123965785207658526764366838814991398313389679482980109486992445882182066726,115783344632151148135594245179566699418703547624928643330931562905517876069541667875712,118371425661136483596839937506085567792609282753454166769511443300843916802292864263830,118933274815845223221766391242755605004295429649041466090165595168710985689258182640014,117594429247272519511609742634317540541780103144462965023571945066411307275679898047417,116218530209922604631011985273150911917134728885184194413956412856111123140875422229721,118514096336514941795165495854261059025700944712731917944854097071875993084726955761647,117461066403197177209853657438433883755978134430650159563357673899290740651429472196832]
def targetLine12:Array ℕ:=#[115602108706858827527022932335101841189113005728617929173428722198589977594533596804916,115545728149039310378109942225985964736779196951112097721449828537928951362947129206733,116102360175067517637848537915773252325407692847195698550665531280472974897836516389159,118690441204052853099094349557444178266573767250809841857221741335116533277468665873972,120147324302424063176403344688380423976940478040503914740727729288181129973496641570352,118640137415612203150348715557731991334731077024016366229571935931015372442284492364128,116537545752923572289124312631961106789287829751255384472759792990800508713802342820480,117106153459750849414759209991160833692154830510307177188925078548964084171827515738906,119164043817864327836074768391857492904683353357242352932349515792700716943134110220737]
def targetLine13:Array ℕ:=#[117016780493443702773200461922705924519034722063916550322004907070091645589054442666582,115855939787954339429612268934543985779569639589023393378631244986820100836935415289284,116412571813853970605814855530273295833478618230006191491817683988563480982873312010753,118230474266822935023334922284681223740327077656110612950994275735116905350096555346766,119159775258417571580438689805309897396126245081776483156061000979523058968571162712505,118008598097429775795435027989118910084132804907779066079917571354585590122518220147258,116847757391600391016339305977656285539993778181586107617528774844726287181630184053594,117145726564204707985458192282255362706971413008785292671897504549277800441079846884092,29761345944145595370006530848723186343470767462600717654899276290862675596127290561149997]
def targetLine14:Array ℕ:=#[115501026844536712546667585192165333719707448610596798798302283984285738280176817436428,116057658870596426278487905447326684110004588552024160028692090461303248974427692131154,118115549228708510547072811321791095021842165170090791109556141181694457059042322478903,116897112611729355421844217534791688831600241417056234378241992131196220110675019251857,116985744508373322039577885657559905982268573318819185534441052134659404916295517059900,116492844448265088163789021240369099928575951685226388487543088191724643448894705617472,118508968136498733915840927464668038846914168917853804503757267301786096088222111845805,29761345944145754072212897314374893919963383982414602491044611693182798380451340079552563,29761345947596634478638377968174155862808015351770257511787376003924229277004668839097455]
def targetLine15:Array ℕ:=#[115540599948974710904290101238705773278639106951920812396560803464703121218217245659904,116097231975018778377124705548339121601119527107673253084457807697598653336432802699391,118260354183829735604108731269704218391129456057415536047345509894695797723670213493957,117962473939666633817558713949925166408659403863334324675173045399280746952924126195599,116452559917364775181218229107224797306307118725178725952784910231188424006319937897246,116532417552620762490981558263111270120678196171354315981567066710492609228991652123170,29761345944145523971440567944416303742935694134234878892429054331727840493783500189339435,29761345947596634478638351180918692512947086611298226470717986264080264076127973049855776,29761345947596634479040113321274438685839760107689314296717505537054133529818968463473062]
def targetLine16:Array ℕ:=#[117485699548806447659508754282112062815624088989236251478446136323882674968844073161472,116283803600118092815327523984954142954662044547100765943277888289478309449507936916224,116372435496763985020283498198251362760842271449015992916817545709698390209860038742170,116486382323277533455588962321421799169641698354982439334008831868848510736733122067235,117920885126352927929222709864653947192922118248036950211487675134165438069522877339875,29761345944145685610340010237799280081156633951732414026405157445020314864282603615904913,29761345947596634478638369998163190839085560697856316506695938345554751642667580336599957,29761345947596634479040113321274440876455334276445275190366891084782638524874754746989807,29761345947596634479040113321321209954707152708611722771460295373613683530721044534688248]
def boardWin(r:SumAxis)(c:Axis):ℕ:=((#[targetLine0,targetLine1,targetLine2,targetLine3,targetLine4,targetLine5,targetLine6,targetLine7,targetLine8,targetLine9,targetLine10,targetLine11,targetLine12,targetLine13,targetLine14,targetLine15,targetLine16]:Array (Array ℕ))[r.val]?.getD #[])[c.val]?.getD 0
def residualLine0:Array ℕ:=#[254752516375833304196342603621482480044290184599094184470155244724821975712156501838848,127393694233443004401948215219607230727537166881414205223443723943581921416708884958208,127396484359629977538396104911005366838740347359967822992070936125230089665395878701014,127400150221388950629777693808747078182660045329815049063482529691688463068204002442992,127410302408606859822933998274461227291218883339291299704830963292494618488860524732824,127405265452723188248408841562680770022240967810219907881152464507018221352812341933607,127397153406321680015756614067173234407447379839088591670037969584545360305779668901358,254757847906792677724720030851378756837112097015872628381557068810111339442365661377782,254750714912163771799134519591811424052808887922806524752186438833087568466479000228899]
def residualLine1:Array ℕ:=#[127389293409640544297319223310828397096215141075984986412005012465487137769889864254505,24831613545335439988717839500635517853957983906332447062116996941132368296575140905,27033979088689277799319205847852727104475864274478522336042620009279154704515035638,39014176020792729755131308729775043052280776631141015934126965067124110439741741852,43590974142972137630609626612226206104226789471670358025295266607752363264333717298,37509805198414883939120574532053987717940524246163314575315894830871559709479235803,26856817191679559123175336604274299182647951792751734351412537571694934800709409575,127390991500633118327194354883264949589024076691253478082866120810960338149608956023941,127390589731734155697286854534726669910414429105284881241074456229236208656016844494883]
def residualLine2:Array ℕ:=#[127371566914487238507576867462634794639339631993757238700986311456592390172908670805126,3025606976877344440782710134819020060682556867302646037478390296424296745,5467586670645675493259695011401995744028191624092674053651704315671452706609905988,14884146748970778892307885714807130205100515097604254840991459652215822160402459925,19460944869852065336006671537038818228080452777850933714478929925982363527267152171,13379775925051686845439829420457358624672018944247756311046698197107972941270893268,8275193874032997792727125370780100109030491967656891814276496393448277769,127364676706220234819071285153182141389714440554681422721568046998732635586232231969117,127368669594485663286347977780194269069171294464603325262293106641418989584640558284952]
def residualLine3:Array ℕ:=#[127367230500744997285299048884424407344632451686809918900846077825857292715513143627397,1067586929922742970583798365097925842076114175703519819580283690601710493,7751065550634613523311988715708564266432343051710196712503151233303854396,3129860184517667532790870585460531859981429790829661594817481993889061503196242766,4364667025831533943872308189869358223807341527760024939123950904619566222754773605,11885130734207875451599188583068723739782381899537386055535856220259797718,5845644359792196004670928628685990155887269269323262119278736721078928129,127355773915644831176066243097478101042395190409240745681454713049500460697014243428322,127363595006173557764936057673535722692324635442442766583476090828821303511455970073436]
def residualLine4:Array ℕ:=#[127367437305416375132024239741835514450328784031193198237083732574707052337642433716431,2077236932386724823119422617434885784629583173917637730925263618046955999,7487693831599417307211981611216888823120807982835397653817172073960701952,81170265261261319909889186378405130925911961710393939751591646424974159626895360,11614911189295140780339442728733581632621104231960131700988524017561381260,9779558899320633835289719096498839565615898815057244559902994069236744192,6855294362146391347836540598196644504989948058182365652713421268920041472,127360445779068225980145930950375426183527166880358448163073837192300147337369476923392,127363238945498981147975064129266500164015790160558852889504530924300985451350548557223]
def residualLine5:Array ℕ:=#[127361105678184789445142272245900590643944571987164735889773717609824517024057775921621,2029086467863060336682956426222896054544455939628284026839822802275477595,7439543366779354353973504625686703810361138263306825944964666095877226496,4188199877661650554428253620707585003880211108354038057257667339514497523309899821,4025164616618118079595703796714359244149427647203468294902071061301325669844696414,1622710348303157596737574027249929522105190972991946511095162453623563132837302023,6807143897622726861374512743343523226035791765411727017010420965703680000,127363270874462477623185048476400981454257799998444241781190828262578398392160039731200,127357535258767198374520089622999620574500868834338127812193157319489350419327015200428]
def residualLine6:Array ℕ:=#[127344313393611504613166093796283715700079763752819149052499928464046184517012676505454,5036724301148063180436042473628367938431537901061049444217770292844806888506820737,7826850488820891124278702945619249319724206924950748386454256523190637402228007552,15603794581731381504862233981934293157901437074589474068909282204987795914512010150,18469880375116980019945286362168662000808035266582035284233954060988821371915259836,12388711431173119035266873997353797062223747433703616030693702712440116779036057957,8139257544950770750374869970642708058566729503085130167584424761418715956059835313,127369190397650599667350569167260948665607461375720277251016483184661662244609854546448,127368793492019710357359821265858176715120280993679980453157009270742791994284771966021]
def residualLine7:Array ℕ:=#[11588425626658642199565635179061953428327938955041883601012719688690502729282692055756,8585745498899673002220737819853462563976642019336933838224635370574987289,29348199784379042899984236412296574141892892498408215723317318189924870382889972531,41175203783378711475175652091830560035030677636734462709906840920124286162153338634,45001553373514645403714601476826938463022758505519863996691022845944301888054115104,38337718635672091817919166782421071893040732884755782371665437560766776610939833545,24533217337064062012637229076316335239805613642200860641657307668714793596451272952,127391659852572388879893054743342378303390446608945126324496055366212998430440072389494,127391505299785516287999901677204117351409579226777639182330504589966800789913000470069]
def residualLine8:Array ℕ:=#[138950507087476351427760306729465928016745491497364934426211089531706829545756455773351,11583878848346408321236932930990100042001027793610934621663635920958492229642966248446,127363245082493629533028703686607657823321136102250667672430599098588426008151668810393,127397113226471984554773738736996815306747229460984911351602264165085868186299159298343,127407037650649938087655939517973523080997643290117150119791723229440073720008870829296,127400922091454498563803646166351523029167603037092045798844464382278879287403418540492,127391149239116730701451453123503346932334964129115469269214861581964584158029463918176,254750358358667690111278951519406624526071641512337534805657674231700547903004184087811,254745288894861106823323513317580279135155294756668799187084244358470119370131448686561]
def residualLine9:Array ℕ:=#[254760322499529660950099760171003709357065276681415459039101428126227586965189289217024,127394487756629383167979010067946412579041294553685329409543026487329118803433764588544,127389116740576736067549302097010794427866511175988298070043693197501293413722286893014,127404479456021316396649353830792542419942748587060616506050329099674820697390744606683,127410134857453837977072419920027578935752091731698226156379495341594027537279613236132,127405714494444358536859004591401779111964706620005376361339035625275647416830868631680,127396642184248377841647713521865444265592645202701327328383513279842688581691107405076,254750714882511420155209296268334156898402615724329631816697500118022499787898702940323,254756908862601439073574294497667106406504231245422705582221938946194768122814465779247]
def residualLine10:Array ℕ:=#[127366422503546645350763055047253505650523327132631344564376691140844168283188458895238,2748270005016619145289970546682406715743241465002943365678659153880418685,2943319123231530149531853349882791400005971528148324152160432137324822369505687391,12730645472082073968757439299932837969351385964745460901531035045324938206033086674,17341833843717975225491188235254404370323794448239891459216690664048110588230033845,10380529229011442848358117189210506841234081433294727309348539559352412263388635414,4748402003471806744829810108028520645884226805935331349435241949057655345881546752,127365552325996457415984423467605794259149416255531746607242387475428510343848026701824,127363555752655532158219120395590568069576063000834326165124726344961700812732222160837]
def residualLine11:Array ℕ:=#[127363157282421896213492922662010492211377203125478666840276334525773012151828623703057,2265363440665218125678607759249690758329559277069763504568803796290941014,379682268970275028416540151754247125840666687583729153482662554914380730482057443,10167008616522697415862594041584818666220005963898202685172434196052785109282173526,14778196987915473873518552940497143850070245839296499289405229862782370460337343289,5090104463167773340923888194502701602381186442545651020050629634431820496443155587,8148994363468189842059689909263046926852136145819165553852938609473143907,127365198581165525700787254822890232786479296571543162794555495623443789119112056143872,127363202007822693431194743608117055011947431051220572671101454368968207634208811665640]
def residualLine12:Array ℕ:=#[127374531886724635831712582536444517071254522735690215053355479539259243209463627353662,5907017644068391764654612541812372377970767830823884045872395605529666563811126279,9214801935514000926631420427762285810963791678052824600716784314102077141,6445335077199804290342706598639130308987599143961949680561594878819152045596031817,12773025379446556028901074875862745455507655064985780648640057425339417980152484596,16464708765435862093297562310670276507327780919557084092461139643563225064900042804,2471813737442989625040610042243114237053605916329751803229356025807213632310839969,127371498597158117817641949192135910181279678253812758771509223950550232210168294169213,127371118365588949244820911593951284267364590450265236709286487996173744073381204007701]
def residualLine13:Array ℕ:=#[127377580576643884608260318397768129703067403858052134131993915603505017726973114418009,8955707562044146590891295796789372834023254806877958617219542881273224986509792676,8197522267904898998626301259250930401210133663208880587682234552574548576,5129357981222308081037418660186222374458001668188638613619722009617647422444458313,15821715295580110739285712730630283529481933310184907204381862264136093411171249911,19513398684684638640923637124912896037382597688025372521542189511427447194782974988,10192367079076920250000342410645262929574239453397843062575445159923391569586153880,127374191226401780327226227527337764660531377134348210687177885992364343687644914471841,127373927481674760828393312797344847864196888696441231990940960135292973614917022202925]
def residualLine14:Array ℕ:=#[127373473547029721847311756285450038772932823685069647515590685833737432674759361957704,4848677947881385642032785011896431905124886541716799728750555108921107610445335319,6483301018384815601301017188837046295452288611774540217272146518276571136,5047492972110904487299533844906674946505664430369513507621245306430837676746791566,13337396019989098952664205090936030011720101465159465731479364094357051076790825841,15406369070521877692361524806796404239161293156669727059831134812224835493585631615,8910432859213952805079420604546069716839174286789972010626099374674834962167979787,127364380510055882943287214573239230607073087624875084120697571971489209044223400133145,127369275187112323765350659282664223546039490367174770823270890884135504234886032506167]
def residualLine15:Array ℕ:=#[127367094676624543632003412454133565180898700626493132571338407948539561141636403555923,1259933724965541378615320150123173052830689233274872095030614223270561707606371452,6255839947901982509108721796526571838656186866558783618868927700288936542,8076614026312574406732302956941974156832571626716542740085756842241816169627610065,12687802398561868370276691607620894005506957502839597494210532889297087513799836852,12130031904368312524196854462645596008052799010687527705136461092756613274752042005,3414361343038804949683298011094277520168851139793904079413649994062170202793050112,127364223148604097734106029402644367744146168083793905223904556551278774101971967153815,127362226575262869958779116917084132451921906874631070203041430844647908974860776215303]
def residualLine16:Array ℕ:=#[127339276669313859833297286264206458371225861464640295642456343535508744741150274921828,2402212129731033161101318320738288290979817974710099313808565720071535784,2790126189781688893625580163305809119394725885048654050372765757809188979733464379,11827004006588758765911797615901071064786208349901849995359249051001067717569664686,15855526584939360128339163936988989282062856438139242377998691161427518377506811793,5742708678360122761869393112620043635030596634050736722025767423856461946946678997,3102533246706536467579053636824735748892997848890456101802254969202127064814092511,127364153673351782183721519993534609200881205230375811431620868293926586668631998857216,127362157100008949914128938343402845307433055160385975610362702344494197629922399249989]
def residualLine17:Array ℕ:=#[11589258634948644353338619304638313563268608409000868462470169723863952443711971152901,8614646561750265800438455361554111356854115051519080947249811778155343562,24831266175349476495488447512266443693166122546840383312257291158493197406044394004,39966218579974145321436496556573101460979353275146946159918656880070594127691348794,44543016700727776417365945950066834418197773959044099220324837114480137459290488656,38461847754988706503985069983626528591761725420933985664757242954665934669264294137,27904156638969712156775612145046846291660514554913777632948321691691707918230760744,127384040385724334663348431416354746872488493373580586276744135263664845357139752043624,127388141886969096413871263133144865824536990787609614253457082851317713115912678400220]
def residualLine18:Array ℕ:=#[127373995885143123453099679822126295440076146873367727951130673514686922044544025611071,3225434101332056735244399674200889386949213445726404312460244390029544255,6325837636185571390086921839662896655956952915010238541435450199788735538885820416,17191767295378287756900279142298295982699499148687683528803993486367438439689873702,23463761602092002491707751531992256982573061164839362496009304563591293927996697916,18083134798140099719228848877393201616714503299256745614522165285113385372163899109,2389022394204009106103741604248558389906430839475489453887432465986619854005731328,127369788695376171166618195976973243483604701566626957372662943075841837136864025254382,127370582248215148529685788023636902839058972626009903704625870129370223045114562928012]
def residualLine19:Array ℕ:=#[127366975989733465439411278857717568830000133621876910267869396575091912854425232741688,1294439766697780987154297466728761626294580405567952370940243316922607198339639108,2044888303928132995083014739449313101158647297907678209383989938723930515265600883,11866604902235170195564031742369763019530457377469903425271946924818965909397971891,15597657603721792766653761711819650277699418071526213283068823215727243521608002126,13657213770210949101937621512373455088552422882633233397190731759913413188029341261,4694327096218154166823425268281917555305857520358764815521394240428129964420793305,127363903446647241135548614359289101145095132217517346440382477078977200780942872936448,127364376718568490447278830153281921389282110109483251596053693189606296283099618583055]
def residualLine20:Array ℕ:=#[127379652444497278427779138489284672742373099429411557411423912322151992867894093572021,11407257676732420798250016855315492512527799057064183114711400655702034385766317164,12157706212664651374399202067816568958425790789121245735474316010641646244964995739,21979422810728563775802429034327777659675432260587336997909413044743094607955589339,22983687602174018191430565303827120199245046572837962736219840211996520581112830303,21585266539184031652787033833119899512329766495610863936023582285898565278071246420,17017037029582333901865813139435720045584697023835777871078469176896774054900543357,127376226156578698303456448604402303362626898791395653772101654029904897471245912749255,127371824349958803557514716538527448911560330213486840910591321014566709532638942721164]
def residualLine21:Array ℕ:=#[127396234103264176545090766002303094750867070050527368110590253060093600553959622462338,21702216542072036692985596232480909689698962223760620036819668542151261267395041914,19110673798436847236517433227159124476442928012501367128401582534054836479287559082,30648892327354734918823069571981623140362385529592992754682346447946965425779435698,45032933029537195931442358022282938979441185093165770206168456061774748447578422572,34731721393573115901997572635591567715369869528404853990971878598499663598917647534,33991694147269539744198300987401358721215923336748129222344902123986688409147273750,127394817155470049206070254708838820861919307734483634184684225762951080733716313796368,127392820582126656924465263320764591485186923791053308406143279646652618471079813579862]
def residualLine22:Array ℕ:=#[127404251547524571653450526997912638406776444370978958577552939184890583274036124785854,26670970883474110558900806659042445974509440289543354413314702050355873159671170468,22763451044878704560736457643272871995235164012264448452798687186092493509939642697,38666336585907643162732019781315816667658497250328511701763128807982802510601858132,53050377291205326012592745191092213962817835337170451026588483450878132231265011875,47421029077626400060481617358560371861212336541009337641656945253855003189996618564,41653077733351402862000948543822493426236637347736437282345921459337327539571233497,127402595025898280143176180224586951114204927814135165858730036879591549436905935648711,127400598452555447873583094611065269268162897484595124900294619008733163023228757909889]
def residualLine23:Array ℕ:=#[127396706998156420326671234885932946456259264087345051668602209233130604977078683311674,23233451127771323478947122066918152315813640815039759299619397692319605543996176205,19244066281778735136564971633194314979000911405699573284539246495279504182864959127,32744497556328065545676910946822553561614750036557320166599666650577580594844417239,45505827923053999233597031678176712576314615437069055502616464764049340948690651679,42701575103774866785127094357662169060195356005655716527446635480980267001201427648,28404841633465453092554393250489430379665212505864120739770936596576504536679877978,127394505211581854514303093108711527786459247569499958940997706664446453877293568935130,127394566726833126302767596433834576279282291810789578072300041159195562711547605389464]
def residualLine24:Array ℕ:=#[127380903925397462313558715510402079872839990476735429242928350585530407742283684324242,11019122591501693559362378305632532356523753057063159514264934379369697833848518046,10058858799938236206895830076136289622348405300866104476865051316543793783585754061,19880575398858666114187486794414092988422192773056953889192128730970928139693404685,30015162220858265216330450664932579778226707989906358107783084330034429837697038504,24991175051557550080629061095117052296545619557479150556095479385820913349666474408,16033151645638075062267311986533242885766258123504725906616809671594873393086875083,127375242271196358538882448832462343367774684663655077822728107918244311928376152620701,127371024805582433730753331450877121577489072163794160701676954221016194249554289297467]
def residualLine25:Array ℕ:=#[127365834742901330675879485252284599935967940756260636819364328103288432843318568673763,1459234074740004831371537539434587570958257254376949185797056135712231072,6646112135729353606637304390344722491554042288436576192790142353946993871,9239050811667849441903987995324106125020772175859229329278319670588456025819564815,9818590221281767023657018186448945265247186080772197680970423328621375532310860685,10870098181656973168178845592389428385312446734078333134782117028447967234106701996,2154427619754216247411931748316617480846085172913564179226584986894537075537763673,127361363547168870185801924287652598141145875629877485860605677450758087680460194840576,127353838596316974399997701708914860827448720088409196234580854760687081448977768367756]
def residualLine26:Array ℕ:=#[127343793602923998882387198680328282871703840256614343424518698416278743058639471340662,3482793752297067584677970808289661520582294593822805943350033824842019818,6098074596487270766948247951655133481621544704631446530557315378728638026887537100,15885400943912037806624965412747749956239366984596394249165796980510044370422100799,20496589314366122841466890461801228917061992155487754701263230216299817517447334946,13630581590375920933069599504957337623163640727933962743489515107806517350342229350,8762467950017549972800087783217905665520717380054886082022194846109809202,127365307194145472457619943272798964456944894934388956811777619288938472135713292849928,127364061069331700058595731375830724873761292460814724355861417759873242880671577340237]
def residualLine27:Array ℕ:=#[127362299031456469225852154419743837915499791598479500024309149826976673722867115047219,2178444572269490392823523254385055723813651219245052317365803573452952094,1829051849750969127785979018129427486646254413233685295686739317745713954655567872,13311574383135819806340719475422272003919218025453158921094351762341432454897815923,18623304895377071982084617836317001425319333868872016047272239879467499836116445782,6620875883469773807771677444908149204714120847557175960672713214821660901886705798,4253738198458527145156059072045798382730662546953314695106785591734206186152525824,127366252983929384129359842111771750570950181336624307764342650654323702296530946883584,127363956393282139307316119153534066254632548133529041349870749281044387550560208831961]
def residualLine28:Array ℕ:=#[127375067540929317224210652458285644083566414597199124384050531127949736934096545880140,7193120379296657649941381102931745814116057807716711703361054024901846970953470629,7977959165983503039125529428522700638006520343021526008322154724798089845484404129,16919540094141261553962527465571471413574882633145630524321332383078230469629858201,25671453576823572837469188281619061011686561153254124646108268322868376073102626002,20400250294859570341167158919263314484642855229446072138474136957864019433422505843,9842559178904147548250239198225265987690621138348003230808250695698698686120945958,127371521523992101698425560039227090927287848127798661276586641176528376382937123276695,127371653904001916871179568916265109929268906458164288381116590233285403964144813679907]
def residualLine29:Array ℕ:=#[127394866135522130034755877927151865723808278417014929723198924009128478454780217537588,26991714970811346763387317908933911027013802463239387634073103936781656196897844877,27776553757255067353493676198115624633782096390448067985581344684684312040287000969,33991346775371657712869080535213850690751112298766488382094073219309601025379665770,43285283028574826122448350080000414791094505930540863589562842688815621659389510553,42408736911001920810339296268052026330552295897232193598652935734294757020147235287,31851045793139486190214233789062392875087796180964443354606925463357482485405738157,127388654932065192979395576173950253358921698832966559699528890725328751725972692394196,127392756433310450415497813858432888712186999108404199529000277320613149307269654244616]
def residualLine30:Array ℕ:=#[127414241394235484921437718049665587328303247926976575901561138806302011502074552304789,43024982404598813412610092204832653862829286481569250467106899747278666843926450671,45526323121896509283618859872325657432267396454403465182460807374972003270816889779,65120892050750106239985416390225856788745597614044037292149218356171649304551300490,65512037730979181158763432019028270311932955758284595084617668288500540392941954118,68463693876704397439776327252573852323981869005094286390025897968468491787100008131,59522344532505659591124881362136079485295086063894597377285187796624565368512827721,127418731464081061617133227499323952119866090757327976936520955886701744484826269295345,127409546517839796576759771219096796583251732589544993713914514536256612777805726776681]
def residualLine31:Array ℕ:=#[127421627424232368024046050205507402144615173750656194196226641145506503516700039151947,49095035306521699479246062036199681408736868095167892080511310095603726607789252890,55961043035930446269944755496913130986678853788974544418548895431295243088850030817,75555611967899265063552748974288411799237593471884278401576551441562435821448608397,80618621070513494059664422157250354484890768384724639024310040640143282717231643752,78542353118267289299995920224248267056117928629918154739034223000106533650734686482,69717490616217625439467342525519611798030511329261831712103610133380671291345398668,127428926610165333594993475735039883182869179796483628990961302554478576439708424343976,127417893159008390546756117201088765923077790347326486661793449422097270859679690851854]
def residualLine32:Array ℕ:=#[127416957297686447017433473969471257388900114526480632949298590468034030604032868272479,44343043753203510522452024582100662336139190787545365097896496290354092229218684115,48806597216132649120267095218399405824271681874145701069030060159453376121596704719,66778455809529718751934484017352448356370948870725231063249159640296999487378362996,74666560306443741251687347712331689627510363148313366095744357752831901476940567631,64061510228163119997926813486894741953183079086988186382103865022909065596347445758,60395069509573777033757675206075821995986841992997262165418021873848466627482799882,127421662277652793804645355006365169731932210697977024511152369331826539482975775938346,127414245708194837176498932483126626671457242801648692050512048574448636710723045967977]
def residualLine33:Array ℕ:=#[127395228912135778138298489325343795980790415921901387964231271774383111044781512591035,25643779256963762377382982658866848829077967861443511008258070773648730288731455764,26428618044264000473377770699815157100670407789376949509658291901877072125237668880,41773733092934735519268002637932527407874324602294148386451548868312436835176726536,47442103239827175331789414083610784713451909878868414842428971319702896284197591106,42175763225936492752239831856762766308875407883360406266985507759957782911546419578,31618072109678552397713498590715615161015219326847758613855045333736866168858462168,127388606299387701983415690123041539241988582334160338755247318163309201369441251823064,127392707800631201792754435962556135192451276947462565149735017384511607846763360414564]
def residualLine34:Array ℕ:=#[127374044865197581933403739821661476716167791800961356615548180333649478720369368058067,5419996115517892896089375981309593791539329598205002396626140109835396145084449580,5622169108919438390967141692666900431734031738252778526541027301434917297355583016,11412236745204491916467439951390623089359847239233541536435432326839699815782302723,23156102021772853009212068372824890996683781601541150997912153422270267454629572700,18132114851898888527257321410487871098420279478842798116391827535197763879989062174,7574423734036453907061823572912118726671230095329350068221122307452935538892436049,127361255165774088907249933250871220222142695303321447841728015247440028886150722647359,127360009040963023502550503191576598263229900144448558842740086454752935235723727982519]
def residualLine35:Array ℕ:=#[127362526794496309416674624227088376066142087684505756910165450739543786798428399331725,2062975120635612999920339588256961406058663916571428432528992187926477721,750448537867550349015461783683460968393436141766200724253053748111606011859603912,10572165134992771327604654900335823446615462908725355834552788351273242170820261896,14398514727195724367430164958985716939975785190173037884444100638383917940766584966,4459616537611063823190282308564258106232909566226208595044677767080522020462592615,7342649318408151392871351231131344201576558517987509624592491161891930313,127359959568085518489441290260460677185160708485321752220286402795762945418214433104752,127358747833523711476435596379614833735172860429492252038780395156294688583461555413366]
def residualLine36:Array ℕ:=#[127366795817242000400301428798946605826675924435390866473187458603201320673368043640773,2322006288305493116478841681023027796539109078286469655064173306727885265,2445644724086665155563364896442191103814643864501171792767225813461099287368695808,12967903462999053275054531324935804042614161303987823577147415297959029680522749504,11657831767284910048964391949020736609267621991674457498212916028917166683344438186,12982377474302455825160940457894176793487023129537012306682194560310638551538686009,5214812538249653865139139415741673324159103118805717479604492293340757170579340741,127364123914782953070968510187214102774119705514717947420692319934217608193294097973248,127362912180222463401836581863893857398192183310788603914057206801101532136225658395302]
def residualLine37:Array ℕ:=#[127377219884285859710572033245123365336484007587726870206154050694717417140144772875595,9379853985295637392577598993523402080735443978427622273397974870676972576785437809,9284557101833204096117728353242677761822458724294315878470296242758320681329454373,23246998811186651323371657236889150877333538840470604658459533549920329296737646011,28668152845415803775292428890027189137548506625664026158490429580519948594108954518,21802145121489173421187676050724931646799131973032373324859749472835554430735822430,13714299267708320123789622337733316910178044545259902206071104306575266955984450139,127375052372169471732024892505411797736004415989605295124420636976267185030257931537481,127373806247357169243213334790356168053964398833279921491372395678438535965687340438050]
def residualLine38:Array ℕ:=#[127401744185624428037596741893956926270832114734815419174790020751914068049214930501791,33904155323620839618208457790675095211720422458880456955915172115334294615801286597,31082070530117238166286993450443826174208090822941466441501044363760791081292513890,45586535009991542519613531062829273791950886050783636307172115200638674727237782510,55402346208611792155727278266374670118667349726476440323927235641721786025046935910,48536338482778149974414382669120827669405709448675106153916431525265438074233866577,35573414087853239005068469088454517679238152146184617853578660391721709835766819588,127400880608225058914254400159607135288057718042278232565009582070879701473226985354138,127399634483412748418338377447088663599842996754722031754925711459981394016381508581747]
def residualLine39:Array ℕ:=#[127420236761242099465227962824205812387422284636609771909101222116496525595723745965816,54113232872146242530331797417872501764560140298858725630962203577582521708118033638,64670923989379647675401485258443206026556993914241886829723758272583375222251006841,70272597896279858537926768954844503067143753654550239280394509572284129322577084306,83916611358198229767162465203883869866451340610361404593467766647856056653786566985,78666945406028284357323186195181888033967417107628131654762262630493056819127814372,68109254287605837724717950415140652377984494283624726323811390536675004551130578968,127420130000938289036498355676224030532876805941195049621401986855295125479624844744434,127418883876125978540582331099406272455529392639265311627757958309951947848599196893908]
def residualLine40:Array ℕ:=#[127424888129466356440001626365639608846521544526402106262313547895431221930718146336327,63129268108514268223685264644889406872323905812165516465971660220277036756688742968,73686959228862895205996389444935192590401297950817839538072459944345436969685883040,83960496558148260145855330695496018793453874459725994819008250510298146877404342232,92576585922095210334409629777987716151939708413920984541397460265865373747958813628,87443406812074338912693218960994851900055150551731077588502053553620437972497953611,76885715694211904291993757733501146934425841618012492363079426899878234663823195891,127427057957429217095201729229818429304256216007155278280879843109722154836729346387899,127422315606274475074081085350679318470153078257876950480568766417226224126324333082265]
def residualLine41:Array ℕ:=#[127420090863206135919073272401683432608034758206627775088843435387789641180490338107513,55929547581814139102447677864298462295728091430628026628955131112104053940197756831,64864528363591016922818197985922009733346010882950145712247374306748884786377977600,77963161087176175366318329748500134521884826756606075402944873786655649787875606072,78050468325088709060780596538556971634816216404282369696969408452336789844333912865,78075710998528158535423625139473842683822838748757861554318771457757117459397694786,69576108474769781972313102556710476583268100644699366066648510411510162081937130222,127423365231908761392972984585354212833221479819010775023110944568237189571923463843983,127419280464027984061896483219421006161893503218182936772310690178463102009548507412072]
def residualLine42:Array ℕ:=#[127399921965512953978132708251922950536714698901380787963093130133191824508169993126694,32081935213003297660063245508465955759128735024974003408916533773416439563980968524,38390172450053840894656608769253830971851304293633791374782934453653011754318588672,49269070823617416650925288282530971794828291166275852488962658272415334215274877079,54695088125919889019598507071176738177510462879769317921184222108274196779675134217,47829080401690741103884340686865378035853133761723086342088965836534206620915604604,35050497012735767947153111395831728826641654507128338500930512813060738167555262472,127400357691148183816432992956946473096402515882503762850673246549219049397583920538102,127399111566335212397424233651384350057675258122006754007833062112886665086723339642831]
def residualLine43:Array ℕ:=#[127376133059735150310512390151453946968266791687906571150891814070745917245938933550329,7710363641300937438628122709871385679823783762871528836115137390880356648686312479,4463553465965799152831552291265613242968251719594880935082686130086346647511594678,21417946969205296189323448780298764667691587677970285054761708592888777298294288492,27086317115524486655591502833455529556686759264273406180906410101420249660705206632,20220309389690844474208171877615568191140569319226374206770911028156347903537008304,4134240762764893642371745434066395570386048457259121391943465161794326789613516586,127364093808843647728090035692175489853770770504278778240088631487678282858456875535876,127369593615358214036403039054224265358121614940229791319742078397215380235164924833369]
def residualLine44:Array ℕ:=#[127367874420553381663113428464691424634936055176309405711028112391299666327802590832035,1935319773168519019754867089029044761365849650180196068612531184005586940,784838787440348940460843459077734472769723984067593849553074385575374823364807416,9821716606314437924033621585326511483529447861583070557646688040057913605246554323,10575175732922932328016539950398837437045245946637715275912292564358493621993990638,9807242594683310262046575916441721568146540020454481272890330576351389347351756133,5880746210220831242390279460945087052544398566684045715766344674139227544,127359993958336021972351620956432592246586276645917452334745293221451091692015518220288,127353341732462970317436542226590509791050312195540771464373793899013580090498767397535]
def residualLine45:Array ℕ:=#[127366179224366811691560798283451434563566617340621587985916256491949599114975511567019,1325431859416360775965023762246350405802650445123427561359630513634006276,1485380928617628167610658527129141606564520301031891318576760759658768387186622464,5385837459574620885267787218812957690617382584786319897844562857988768401943734983,17402740482785321609687136743180182662095457431650348713978868784986216207189411472,13326858938761312088477502582763470198970396859385469960936372672497261410158494001,2469150516486325017140696639267294957738214370441428699030243597826725807923423480,127362463108847944895032306379355067336143395625135506039748533925685332850833740529664,127356937076834363879207174425918001376800565393560815066745153691138753140125705668702]
def residualLine46:Array ℕ:=#[127371800930300623976197170198659890291979356406676888697581380398311087372038772459139,3080764329910624332070533564176678433280815139007993000838899136532309700798104417,8006328227643879748027593770493656454310547710926870869901280157495525796604858547,18638010488544168143695633491230578231924917092188087028134477555467008105911590891,22464360080810692737813681667422105528434216148557908202168824843386589879589887469,18068197619058631879227794836166281798015988159251853157415385831607228988766942975,9639459853843639605622824168373424855475339131201330897359686793279020564960327289,127369599027933489389941159115148789159928637797500235815533735204168212138088625911988,127368387293370685883386724692012748514888051440114635712399406515427068955877170026045]
def residualLine47:Array ℕ:=#[127393318226872845191288684097527519450667720269510393090745156901858346362904251751526,21871272992090671268122838731855292403045331590706702045128953560136448927224607533,27338859660344783810152507666911244926306779274291460999873168110815540053568438645,42365199085636169390013522938055524770422644546052059674830589919270514363313015882,46191548675995682156923428356295467108419677977252199512484813198418142349551375215,36920307673099563626389681657364948124454980113228127286182248219355340695012756023,32460691143326834701013518434188442466156276157190329967564087708397132360477587545,127392420259222964577932084811951762171364614603295397637568310292013671857609257499284,127391208524661165572030029165222287563724892616613085859120934206757277432331162096954]
def residualLine48:Array ℕ:=#[127411263800660432524175095306048308966917338547608119130423771915129800082014732748075,53196622690415010751525199433446781952172794939754893436919649278164525086347349992,49761418785695029802753614452518583898278207135805834976663544291666486667071989949,68615960474284536975736578769156834214985195687684794947939102734610277010216896465,74058651838307746514120100775948637169759945893952996016898626112851253112609572518,67192644111914092320327031877643192519979882508416006759982960173514127428540764911,49446580095618886919256903944675796982022735331755157363536853933026630776501227349,127409406148175256630150326333162963136747789048096425281404125123793431181845110060953,127411202923676021573637999786299428340789011718625976254029446952680732875070853529087]
def residualLine49:Array ℕ:=#[127421132528842142679378851071897567927692839303210537104721525661825544052597283325761,63065350875240387792522402242180824183754089065442029608012641002976042367762094547,64302010392905560921084474815412155292325318030092773978021575282729959755879116231,78128627983523647053386041965502736168210553580355558358613086405669049638369011464,83687806189695930579892432164003656703584669427167125413382707089028089799959580113,76821798463862288398005137818245742744158219931914956261995286589766813075213250190,57227229531889075133032756161316624029169791381095000304137398413105443414982739170,127413690571269095293159482883058251207039211656797175317677677521120756915104226117666,127417548214374806463627610960509100530939876379351337527735543499683800951135348932633]
def residualLine50:Array ℕ:=#[127413357205839709833555249304447345633479589417979872551740388835887698494623348840765,53667317534235792806980030113536291690044731148447272638067258535706915027010690248,57729072446200759439183293198784921384102199477845791417837901729414887508906881212,63026907910784429077392828056440642014432990721589880370064737762467890577300611842,73744507900417033500258657672851297850698286775066846235079128163492194129415822429,68936588768687449375960301971823722756346408109474766821444073271726165335883685662,52958901535700656201923931027468803357779532387464679391118560098467603451656696395,127410079826546871564272516571130307549142982546254034546275480985527962223170956948614,127412546806661322400364552599795556831544466931740588478539874160211024702321936715564]
def residualLine51:Array ℕ:=#[127391539776171969545712251550763942507988947781187524663725713578785311274581361959015,29223144321769170378205119569297493974507744172437053505966158918911436329181207877,31065164883712554323176930405245139703003383500821703709219026451474966270536058776,41701710412686162635597417261489789603084956810382963799642891654705691846871739751,45528060004650169668106051892672214248686301401338206228212662778569677625163638804,36441160007723988950186989483374356045677681585209874461089415909577135755731724469,31981543476193633261318981292158447584773315493758642158783881316627823446343297071,127391941111555170453399653681766080825970695169691157917003216260187825694680019085930,127390729376994227965003722100910394527568261942900272036591864250724236063653890360592]
def residualLine52:Array ℕ:=#[127371871679266182082382796516237410988048626607413159325526713521614462981425744414950,3596025528360151363372326384608469086135279440067249807032560982051325863,7917515695215330753555179175075982714850457500253272648819415983636199113232582169,18796414068205657163570501295831631121245030682624188433166418859539534487578924146,22622763658565169930409971355485454542957514446578630466695947181879608667462154484,10228378423668011537385711793672072928405853023077793725903707469998514137467090563,421135837572441810341804793238255092011714756511167947970158987549074078975406825,127367126635244086989270439172878059176556035765401932365286033883728228632881281388448,127366972082457024680233034031297409645453164668700165136078211695841489807766637843262]
def residualLine53:Array ℕ:=#[127367840030302742517751758562089476722114540746077468733061499125510199121511653099741,996628350411092073366700271118819016423079075258183280525554708493948931,8250525522687001522285982187397195349681144872424940648809300970774258330,5963987361530155870417187954957191658312395030803584248892846540481743999457118482,15888411539483688752670024936493860576672362813621824253535911948078615661866312643,9772852342709917139656447144178209475673769284178157621364833241974497572582211851,5872739106348718592522900564226734061000349325352437978361873188207501567,127354553467024769323338363994786485862141441898378727596638469930744432453765713362944,11564780448521903588020793664015218382711578349368787657009126148664623211006317793556]
def residualLine54:Array ℕ:=#[127372412544115089630413274786558032959214600257266298733715256760846627637134237931558,5273055955130908152829289853764187831755820877780576403096273498290364565272176460,136634674467709059189549868118508821327335617277594071437219310421572060427851471,17364065924349545727356167460084617310204812060209417545773826604790882877608951797,23980541696518691154369334315161689634338425196946012800396357887905904017629462992,16814516666272496521844695253401305399309102146468387612525434967716294999322820268,7041664330752662362302524227344070548187918823447254187407546056284448299386223424,127362721325209119885684264576826323528318537301943164398868644126713286919685608046592,127368642267552496464417498109080146465468684846911666042274995545262552698310672338634]
def residualLine55:Array ℕ:=#[127363699305191661976432639154054492226591046030320196690122436156463984958715003402404,2144313279956419805376315384913156608368169805884716938311764368291785248,1594804451424409864327590848783742068046178445371975053191058050084454157997080084,10631682270362070402192907092574152881954879097809590885427706705375898943610800499,16927877124803164491829821276812113938795324817505009848339295089200513989839284671,12190822751616964657037017490755048002457535227920903662318802205353232149961096782,2383580164284310817865454729313507038841399508869643824072748581348377947872978453,127362377538493429043410525037629318279111434656817677658374360875043787377830673776640,127361589602979899320538760661438050190952654313073233827548240401018968921937904942578]
def residualLine56:Array ℕ:=#[127371100388161718557755888567480949922916286092378214639175010959134737726977579575351,7943105742721751729278441960572986212384933778051999944141353138780407661405035177,13932567356392945497842588554387770962019451505555187708171918661036589451548174906,22969445173423594208499762040226596817415886532823122204028443307556080449721958076,24390561486720630626188816356789862620709862377800523985390905724097254732234767550,23622628348976694139624820015349147968614017860229142740807951367619972981628026869,13815385761636033195988259791065600830293750910350705866932584673956726504654235580,127373809344091785266441026619097636410303751378922447045104173314621144483320815517380,127367157118217269632502416802702487046795679382023105812269355968706983949583204349198]
def residualLine57:Array ℕ:=#[127393361185736167568007511576872794692769941693268559574861476932117449327367209374503,21301112744196668490100197436433605488884499180863118215607006584314878505415643174,31118776621165983851786293075742360711110140188484667275955708741059876328959112182,41771996211860329333917083150133047183284291990820663003117533486672715443287212072,45598345801659830088346815267321387320762902314285147753866894942939565696269833131,31543965177393417126088854216089782789008614576090714431455994856932995628158723366,21736722590052756182450429692519846517996333252675093997422693718399574971013853942,127384739190982765938817217888865030467672398618476634184307361337809283450291014006206,127389947664599552453592718338885535218907194397917406781035507621876729730760248134651]
def residualLine58:Array ℕ:=#[127400904461392298487286774754256421836036943686476318968300047710760322738254148603551,33516251822712741846697032374220277918352309157222314484442824493440245199747253949,38305991601710636167701730846981363699756197163227687954107479330180542562635711674,49075698034554055637955389113081167752529714606107049667079401380911445736161704160,52902047624913568404290895782817038580361938819856354523357008277254144948466802903,36999162084969147578130681007623710871576369707502814639534326255073701872164719680,23695693155196961429872954162701017844839641035497387538452877963787201835654395148,127388759029152856371045095037649595758858683978284067715280935671730413419961033894245,127397251366423174707419552964172281099791945077815482640757264672565082701263306789730]
def residualLine59:Array ℕ:=#[127393786142704728960986838093055900822281203619824183116818221500287138032498540551804,29223028529443009050401561685716562748098481869834237412378322934209594537918371482,25483986182406486877314227866042788283947925569320915453678302681063805086710664604,41412114398710227243927325550052327637612623218865675976894994449459971650761299028,47296552583173798067851770864518537330519418262275070570924966953297918794280590927,35010548742215797332627566801899408938155401978731399214634659934520283493982029457,22364663086408301228512353162880878686579821757215521624375514365076931487528578648,127386037336092807376467642387864175578201243821938177571573385504251721592732765029728,127391958278438197216178452435475133118659553356194090250089052652636587336303295828186]
def residualLine60:Array ℕ:=#[127378452259491397056865970848318392124487748504959944990635848164493512714379536175695,11669410966089522242302864698906880989081538004582242653487211479439833878372655308,13269078683442938743426482877822035794681763769886091832984220396471766935106898775,22305956502078081719682385576603343957682509956909128919756292887707615725334221665,23911413821345055949986124182799270541932563849782271160298073414319049792953735996,23143480681843492699930282873319153087231057196797454932027744975850664067493736395,13336238093841908663557129605384255436374317306110985301838552848110563575415822226,127373330196424847659414719554785743374147120705209633222575103358588103114643543781018,127366841121605629436345548986425839887017877175025015803305321857613989845969199548359]
def residualLine61:Array ℕ:=#[127360707353397813077429917169876944210324170842251890554198264842613937808094377557993,2181464086472403233214977427250224382261149221403188243905035783040443013,1842020563551598685190856676641130739163450020374654094823334833609578637785347482,10878898380582247395777594803893837678275335380396890786555164523321515829604001657,9176870461878243950976136257574240850982347665897528053427952207044397236660366402,3061311267811466662744396138876214020791068837797318349529609879075883762097110461,7347609948133910481839859448036525395132771212971763620817470838649389056,127361051140112233540057822774937235745458345043387773659689766390937660827818262528000,11563394069835902548784265863227963804878793193137306126327625882733336583182595671625]
def residualLine62:Array ℕ:=#[127373280521615885840865428620309579998201114833115916640786012265919087792546196338797,4655652535888819469064735303066390890230603165427308397565202740735128365958276910,1582762077548258005498053058408105266664455302292336863106252346208778875039699554,16717714482172926831498158107543657702423824681178371525951619121177513549384317552,21294512601592310166707381330721791388683904860736178901445567810677371397151645426,15213343656783924572211819660802273483439729076024786679468378701545673596705362939,8702104629519242112907959023876299305666289517964300468678282448457521288,11571432674397784608459042917377685896707192364990134467573237333592451221783318636030,11571432677088893216197784732615133328121436664452770497128482888156425546217131424060]
def residualLine63:Array ℕ:=#[127394569476188697739538135293950112218480207772126310321143852966535764673510790898690,20808185820783621875855759509033650242616680582059940626580091801259470563428202415,28998739259045266732725508423670263637012809480734353189989842809429988861007865233,40825743257885548103485943346346219478545824213538743102814675459916873012963800265,44352075543832508419184105300079620030775174872062591922608779935331239931708586207,38270906600341466698454101155758176185856850987507874571526097178380319815700417160,24183756811730285845708300012880357919427640019139274778141106836444819476168537300,127391310392047055103726035838302748712182754799682049035869109340589292780195489513472,127391155839260116702603068257452758664850899711471218523381961322653989065859209293708]
def residualLine64:Array ℕ:=#[127367030064638547899644577956782949449688558990777087467078977640279805885730677323694,577077660309333370923987144529406330343874140670160844942165077864247244,7894546386877780937384902863956759438524079061979953214034817343876530151,11506723089006776420261963189221747438196606754287292683093842965231295402040438160,17462026032013731533691960418658466289117490873704660504738377476987989499213678937,11346466836709870133332564538952716331704214593119816740527530007464061881053988405,1573614498876198551284293697100212367518877813842086816194085470965090038101083564,127361991371877294714826613923541877541321918148763806373674690426649728816239588933632,127361836819090478550102109293339874838454569023093731521427881393803368671467820324435]
def residualLine65:Array ℕ:=#[127362635407475927450877322667626560939438756999480599962461820527234963212266445522944,2347726077247019764942834961228910924355752040237272210582983614070291387,7758182976607324573452165722143998407366275625166940570903682092642637049,6631644547726355338043646957614315042837375848411472064731704354816719387090870360,16556068726175573799702451631667385178000205039841564827813777393943413573535558345,10440509530863705294878058289119629045882797528429544027973616854761093680490194853,667657194034534365208563853833162482561831452440138790592775803010878770897773625,127355221124211467139573692753494729216087669449247507023640392245092432527127543289573,127354655509507858502355462906675277730826991181247491454225394095753756318134583710935]
def residualLine66:Array ℕ:=#[127364395910400870997797993224649607896090432902017414623201843676181132206824150365759,5588705190589394591039525833483762085495936741288774076578557791240794205175463481,7205046969663548261873447230544953463188740999367358892813526250654840799902125863,16241924786134184960050447415332177118066752918899638301765189074293554064820170759,12879901478060926946015287379594357373571138889706678987019316383890959933760489660,6764342282749058441189029737760212108761717004757474627021221399838465860544048033,8483836901248635168413557226385408140630820462338294491784369454790497269,127366414166517218590823843091224963725574360802275811534875101393762812832018281309844,127362252628482249391346065862694802995880178831956489463412397238801828344412519858966]
def residualLine67:Array ℕ:=#[127372591211308488460605550651796824877514854901573678240289170698125881568858291168570,8756082000235436357915555814153074069096183295936215573221532415985455778661255009,10488910621458664016872345402923383027388353194558166375266598180517566432585809987,19525788438489312726955120140258137372619979004375265889746506444232128656826332567,14315260214738046849017706380558594451093083601023200013588851817655661517575678010,4703474676994653139572146417371692430559214367484188986542609680850088064993781275,7675658580086376162409157407624957527968772254403832448538334464619577344,127369698030169942234101638308721139915454065671753791815415349648486789797861149156959,127371780812130436543950697345869558691696449523054766632946490209132741425694690601469]
def residualLine68:Array ℕ:=#[127373235246909358198232129109809268882553269939089333584138881560984355390563839744934,871335475070757490401981534162218861956776505072863994567720184573190670113666770,7762585879754306045718210540842263121140126610360213606857555666770564714562863686,18857552290889012813389923922907356331446323249837402859089829537980374870017579422,17263905766124167026388520875782012726340980675295205510464549914806715506770446618,8309703502345463361085474118499273480968259892245743994240610499844290084245423606,2215565841766134425507655077936696958853665985122049468629029387550979603728171658,127369342201079104213283411708724939654530342814935442845668912992975998905268515654246,127369187648292808968648221004458829949437850046070148408567738943334476783687425920516]
def residualLine69:Array ℕ:=#[127367025201370779523684562893067970198009062098168103464438076323381702673818788570245,882021617046716791452463587499717649659915431959511752098196433004442426,7896972782005750812904276656019116292425541607804727957135252703630327808,6815985553835082956056757486699086757668571781366478506548809851118549783185265976,16740409730526674654223717192712754090225738837383136285943508808254139994776695041,10624850534553883056662730806513647445571858385163082729789522834994966086627208669,851998198581229633117302245015490119539652200599575528432757576049545429001464433,127355568616271311245711040739921157420103475736710390273943268071805518458848913915904,11563236708388390059790983510050674504777813423866023163073539594298516423448690919938]
def residualLine70:Array ℕ:=#[127366782848528005820887716847929624778100991322831228629996267016085227974694985050044,2125036917795506917618042185741942185594736684073342128296107107211583227,7535493817085376367541254030372480001359562464878315531809251779428799894,3508500315502626316031185888820540720478893882927994389953404582903996198420588476,8085298437629003976022246785616298677546288763829258693720089650539458660908761201,8715670569193939700223928010315735110994604759631127631197449546761972321389467593,7101465635204938723854345084524528664186271633370505864667357575248903509,11563548622622718713508742033050627821618152293108126855955846812863925295033838731264,11563548625315067182235102834189079813752290145225625647335973192432535936655879582867]
def residualLine71:Array ℕ:=#[254750358358665022667194017024401221316340028489222662759922539434475717578414895618179,127378660599119431187161810547701130141489299735075780390202466663534554818481458669537,127384758673712435664176513784072936198830577756910409013954385174023324760636201850027,127394546000058526183455470275363713216034237238686034615988081424080196481495904601738,127399157188429910952809197514709287482916251736610324697773769262366668759632509747917,127387635528173857925305317104043128959462891166278432616686300390288282295068190334063,11589301391895962024960132925566049621109428637874815050266951852413117262677297745777,138950507087479018871845968746839542469636852552031859197506814222180673769205367217937,138950507117131370509494077178124889538619774611389989831165319128953291055043684001114]
def residualLine72:Array ℕ:=#[254750714882508752711124361773328753688671002701214759770962365320797669463309414470691,127390280566859763437412591727787957412838236223829686785340161251259203571164475762223,127393070693046983526972055294033303873585287891018233764342059227623491662796830259747,127401807553559601623231500724054636157654916643272825407820055633466277892727510469526,127406418741932303736458993520925808498597256993097272164476637978104930948548553729145,127396023275535721348045059886664666471337030641567369980757288193917476374792950277082,127393383100104067761750679571212677549563579207142193997373634856671386363786517550226,254754434240209077599774805996398732919344903733625771602571103653939664831544494014592,254746836224549318014411312482349743573008736836793706735968797360133623285168707374080]
def residualLine73:Array ℕ:=#[127395436064183203622928024500944613207047519438172972244729483683252709966796089998241,26811195103270173085953154055641233539784184997405051465179655075166208619583909862,29281040372762211308040467630148583019542684768910854175366688540163894158146380363,40446871542440302365217732927184185387862970484396016655213524419292451267255044977,45023669663329595913081138062972220217708367912812646898667704345372499586146783111,38942500717524716769845034102855507259725890572001333048369465963354454327122306067,29593447428964828870466810205775560177346567433879875432244236143180208802856453107,127390644587534096903293056186039818274423177056458213140870052018500402246125344528040,127389915821775019821303753429465985331257519158507299050318593129950793586136843757479]
def residualLine74:Array ℕ:=#[127372662886613101289650319156793790689527331782012534939417710794943799513165753042767,4038017531260827981039667146867131061084263211798064817026642757483801201807017143,1632784259608808531179120853699785287296293108585850345664550255198045976653812946,16767736664729162936585193595351738939858523896083737766948924661696603175033924768,21344534785610449379983601268297767594999790093673190974773791518118259219039989942,15263365840810070889126273714747092037881683456150201811428156620848970893375996511,50022191264271922902609613785869606210707163131342186606054911332647524267809431,127360690100379603873851766768830379801458712053857523890456224720776238620625564914923,127368064812403221263042586967783295930965831645193401282889503038138467801633714427030]
def residualLine75:Array ℕ:=#[127367008527310049537594919377511457515732226384325607480644426560252737744182870806148,1872772697113504453085817882756582299938667275047708165515380335079097244,6723217583993635960543546443153246675213535773072514702955301080395704632,1848504925321095513705743992404610216057034242088371116528943379924569961271447370,6425303046202381957102287366064249738506286066140640764195875791476051825106434409,3352644163965952855974059678453385862332836640480402673548155037902882003281311442,5722302603860661993146278173529636687575372611689683309993372841018420989,127357044154862701342273177439499030965592527281062661418833602343552591067329513654241,127362810167392431435508957552765254865998965365223157966981260078846891166025005369293]
def residualLine76:Array ℕ:=#[127366892040468160707971924523607446667648333279586502455682157521582468478686330923236,2133017062241518740784087379462843201377008298588766800364178897737106928,7543473961027424800789346630213121466936696902141818777879948602376192000,10463344026837279108688687226085627659652425684186465518675344475060961280,1080571788913105265614520160995569992810432135114888664805250777473746959530493211,68780511622903144940916787768825976079034734065888006701679699642919943084717077,6911074491784995604642307985741154871803186693025924738956411613860593664,127363288474859353623487938038789106501341304620867186121908783300588490221541658722304,127357552859164766544493687412686584391223086421693928955730430454052642174004051850683]
def residualLine77:Array ℕ:=#[127361733618684723410870084784343844894556466473508311946937603968625777754934051124302,2156040856761218895092049588487217329851898364279983561338718535981949932,2058088601670555813136063599827647704312066425071676705585401146349736171835228160,5674970303576845969881928620301187616606125446597274015162422890547939820523519193,7413125355991297252801682878512233158492078372549286506603510871189490335049924847,5010671087440760756036030719685447642580343903892008055027135913377106438461100696,2370495657800435439232230624831129177290898766127059780689528502887060377494880256,127363421635763453429951135532394766841197977744595240740364132294064947120890661830656,11563368827160977794967219687456672992279429996959255188551757014482635923696154327313]
def residualLine78:Array ℕ:=#[127372363911437155224191224403108373513735610069942335969227031383627496462243685561528,3739042356919256787543642674392437576966862301354197217262779285897108071793075624,1518150091237175150297780670857752584134970246037723205080004893681612631746576284,16653102494599902792212008444470303434091538898122175642677005218189065855273429186,21229900614820266142873823073764981576696332154903596094188046640533867884175371480,15148731670876405158140561394002615256866985408806504966866487536069373810478055041,98539076628017061356145328287269204024475830511458907080230766600315504636803484,11568972324085655070288392921493849770991541777680552465721968568463180462198670491648,11568972326776205876730632235094935747506171887312813615192092744154090889994610730774]
def residualLine79:Array ℕ:=#[254753586757905084918605848245308442316672052074465997252251868489280447395884777560648,127384961888823244456936498320302932639289520005998014679847059642137324130114476406029,127379433511319591397624147261146882430885145072335325700861207874902220082013866757103,127389220837668388911227885590111277072359611868812294759823176861337227407488290353665,127400543567116147001900310072351470293580318858517098102768319248629053897085822488723,127395519579946083320274103249946744694560051641860119662844527511101440208923610352436,11589301391894722163972932490531660895056900812215974502692382247101760174656446477163,138950507087479018871846387297706158304304218279027881411757125441873952998372744012896,138950507117131370509494077178124821081883081643635124763575606381695739698916261798417]
def residualLine80:Array ℕ:=#[254745288865206087735313355499097608771017409535077034205860170846180220366961862928353,127382762070711841293759418941013981939131524950627915431426475536122353898674087737557,127383512519246311621227078563627429461240703084859283622549244929893026827014189051760,127393334235844367526524553071040602611640116984379641498993135069546870968162729621776,127392504932904507653968895461389937872974015087756750891913331224864088479535461636588,11597862480018640546062523449794594325626755418791599741568017893143404373728497476099,11589301364934718988773651417326229898117400738860558144333258691912022908530813245231,138950507087479018865568853854647622384213502412913096895676380413888222376463386712538,138950507117131370509494077176663287386513747404791346423504398587296515241670114141448]
def residual(a:Cell)(r:Axis):ℕ:=((#[residualLine0,residualLine1,residualLine2,residualLine3,residualLine4,residualLine5,residualLine6,residualLine7,residualLine8,residualLine9,residualLine10,residualLine11,residualLine12,residualLine13,residualLine14,residualLine15,residualLine16,residualLine17,residualLine18,residualLine19,residualLine20,residualLine21,residualLine22,residualLine23,residualLine24,residualLine25,residualLine26,residualLine27,residualLine28,residualLine29,residualLine30,residualLine31,residualLine32,residualLine33,residualLine34,residualLine35,residualLine36,residualLine37,residualLine38,residualLine39,residualLine40,residualLine41,residualLine42,residualLine43,residualLine44,residualLine45,residualLine46,residualLine47,residualLine48,residualLine49,residualLine50,residualLine51,residualLine52,residualLine53,residualLine54,residualLine55,residualLine56,residualLine57,residualLine58,residualLine59,residualLine60,residualLine61,residualLine62,residualLine63,residualLine64,residualLine65,residualLine66,residualLine67,residualLine68,residualLine69,residualLine70,residualLine71,residualLine72,residualLine73,residualLine74,residualLine75,residualLine76,residualLine77,residualLine78,residualLine79,residualLine80]:Array (Array ℕ))[a.val]?.getD #[])[r.val]?.getD 0
def lanes:Certificate:=⟨rightRadix,boardWin,residual⟩
def paidStripe(r:Axis):Bool:=(List.finRange 9).all fun c=>(List.finRange 9).all fun rb=>decide (check allowed piece lanes (chair r c) rb)
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open PackedRows DelacorteNinePackedPrices
theorem leftSafe:∀a,shifted allowed piece.aa a<4294967296 ∧ 0≤2000000+piece.aa a:=by decide +kernel
theorem rightSafe:∀b,shifted allowed piece.bb b<4294967296 ∧ 0≤2000000+piece.bb b:=by decide +kernel
theorem targetSafe:∀r t,(4000000+piece.P r t).toNat<4294967296 ∧ 0≤4000000+piece.P r t:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open PackedRows DelacorteNinePackedPrices
theorem rightExact:∀r,lanes.right r=pack (rowFee allowed piece r) 0 9:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open PackedRows DelacorteNinePackedPrices
theorem firstWindow:∀r,lanes.win r 0=pack (fullCoefficient piece r) 0 9:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open PackedRows DelacorteNinePackedPrices
theorem everySlide:∀r j,slide piece lanes r j:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open PackedRows DelacorteNinePackedPrices
theorem windowExact:∀r c,lanes.win r c=pack (target piece r c) 0 9:=compressedWindows piece lanes firstWindow everySlide
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
theorem allPackedStripes:∀r,paidStripe r=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open PackedRows DelacorteNinePackedPrices
theorem coversAllChecks:∀a r,check allowed piece lanes a r:=rowsPay allowed piece lanes allPackedStripes
theorem rawLeft:∀a,shifted allowed fee0 a<4294967296 ∧ 0≤2000000+fee0 a:=by
 simpa only [piece] using leftSafe
theorem rawRight:∀b,shifted allowed fee1 b<4294967296 ∧ 0≤2000000+fee1 b:=by
 simpa only [piece] using rightSafe
theorem rawTarget:∀k t,(4000000+pair k t).toNat<4294967296 ∧ 0≤4000000+pair k t:=by
 simpa only [piece] using targetSafe
theorem rawBF:∀r,lanes.right r=pack (rowFee allowed (⟨4608,0,0,(-278098),fee0,fee1,fee2,pair,half⟩:Book) r) 0 9:=by
 simpa only [piece] using rightExact
theorem rawWindows:∀r c,lanes.win r c=pack (target (⟨4608,0,0,(-278098),fee0,fee1,fee2,pair,half⟩:Book) r c) 0 9:=by
 simpa only [piece] using windowExact
theorem rawChecks:∀a r,check allowed (⟨4608,0,0,(-278098),fee0,fee1,fee2,pair,half⟩:Book) lanes a r:=by
 simpa only [piece] using coversAllChecks
theorem allPair:(List.finRange 81).all rowCheck=true:=allRawFromPacked allowed 4608 0 0 (-278098) fee0 fee1 fee2 pair half lanes rawLeft rawRight rawTarget rawBF rawWindows rawChecks
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
theorem allSweepX : (List.finRange 17).all thirdCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
theorem allSweepY : (List.finRange 17).all finalCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
theorem forAnyThreeSeats(a b c:Cell)(ha:allowed a=true)(hb:allowed b=true)(hc:allowed c=true):piece.lo≤trueValue piece a b c:=by
 change (-278098) ≤ 4608*((0+x a+x b+x c)^2+(0+y a+y b+y c)^2)+fee0 a+fee1 b+fee2 c
 exact rawCertificate allowed 4608 0 0 (-278098) fee0 fee1 fee2 pair half allPair allSweepX allSweepY a b c ha hb hc
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
open ActualStrictFirstSevenPins
theorem literalSevenPinFloor(q:Board)(h:Holds q):(-278098:ℤ)≤bank 256 (fun _=>chargedWage) q 27:=by
 rw [actualOriginalBank q]
 exact forAnyThreeSeats (q 26) (q 53) (q 80) (notOnFixedChairs q h 26 (by decide +kernel)) (notOnFixedChairs q h 53 (by decide +kernel)) (notOnFixedChairs q h 80 (by decide +kernel)) 
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor27
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor29
def allowed (s:Cell):Bool:=s.val != 0 && s.val != 8 && s.val != 9 && s.val != 71 && s.val != 72 && s.val != 79 && s.val != 80
def atI (t:Array ℤ)(s:ℕ):ℤ:=t[s]?.getD 0
def fee0(s:Cell):ℤ:=atI #[0,28672,(-409558),(-603024),(-646765),(-595485),(-393687),66517,0,0,(-546992),(-807674),(-904957),(-923105),(-900346),(-795898),(-526805),78984,(-408703),(-807674),(-947961),(-982778),(-969680),(-977146),(-940275),(-791802),(-380639),(-603028),(-905054),(-982778),(-932338),(-923634),(-928754),(-975098),(-893690),(-574355),(-648555),(-923105),(-969680),(-923634),(-936946),(-922610),(-966377),(-915245),(-620425),(-596365),(-900346),(-977153),(-928761),(-922610),(-924658),(-968954),(-888883),(-561300),(-391454),(-795905),(-940288),(-975105),(-966377),(-968954),(-932089),(-779514),(-345395),65679,(-526812),(-791809),(-893690),(-914922),(-889079),(-779514),(-506106),0,0,77422,(-378616),(-577089),(-622940),(-569594),(-362746),0,0] s.val
def fee1(s:Cell):ℤ:=atI #[0,73592,(-263772),(-395798),(-413854),(-388516),(-248158),109905,0,0,(-340791),(-494977),(-528769),(-535442),(-523646),(-483709),(-320089),119812,(-262918),(-494977),(-532865),(-477569),(-450945),(-472446),(-524664),(-478589),(-234342),(-395803),(-528769),(-477569),(-365689),(-317825),(-361589),(-469374),(-518525),(-366618),(-415483),(-535442),(-450945),(-317825),(-290045),(-316174),(-449294),(-529234),(-386725),(-389396),(-523649),(-472449),(-361593),(-316174),(-358777),(-464513),(-513466),(-353769),(-245925),(-483713),(-524673),(-469377),(-449294),(-464513),(-517761),(-467585),(-199304),109061,(-320096),(-478593),(-518529),(-528910),(-513662),(-467585),(-299649),0,0,118243,(-232319),(-369352),(-389240),(-362111),(-216703),0,0] s.val
def truePair(a b:Cell):ℤ:=7168*((0+x a+x b)^2+(0+y a+y b)^2)+fee0 a+fee1 b
def rowCheck(a:Cell):Bool:=(List.finRange 81).all fun b=>decide ((allowed a=true ∧ allowed b=true) → (-1473147)≤truePair a b)
theorem attained:allowed 23=true ∧ allowed 56=true ∧ truePair 23 56=(-1473147):=by decide +kernel
end GenuineDivisor29
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
open Finset
def chargedWage(i s:Cell):ℤ:=(if i=28 then fee0 s else 0)+(if i=57 then fee1 s else 0)
theorem allPrintedFees(q:Board):(∑i,chargedWage i (q i))=fee0 (q 28)+fee1 (q 57):=by
 classical
 simp [chargedWage,Finset.sum_add_distrib]
theorem exactPrintedDonors:labels 29={28,57}:=by decide +kernel
theorem actualOriginalBank(q:Board):bank 256 (fun _=>chargedWage) q 29=truePair (q 28) (q 57):=by
 have T:(Nat.totient 29:ℤ)=28:=by decide +kernel
 unfold bank scatter
 rw [allPrintedFees,exactPrintedDonors,T]
 have e0:(28:Cell)∉({57}:Finset Cell):=by decide
 simp only [Finset.sum_insert e0,Finset.sum_singleton]
 norm_num [truePair] <;> ring
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
def halfTwo(r c:Axis):ℤ:=atI #[(-131348),(-369025),(-449921),(-489857),(-500238),(-484990),(-438913),(-352897),(-95721),(-274708),(-455041),(-496001),(-518529),(-528910),(-513662),(-489089),(-438913),(-239081),(-360724),(-494977),(-524673),(-489857),(-500238),(-484990),(-517761),(-484794),(-325097),(-389396),(-523649),(-496001),(-440705),(-420622),(-435841),(-489089),(-513466),(-358053),(-415483),(-535442),(-450945),(-362881),(-336257),(-357758),(-449294),(-529234),(-386725),(-395803),(-528769),(-504193),(-448897),(-422273),(-443774),(-495992),(-518525),(-366618),(-367131),(-500097),(-532865),(-500097),(-506770),(-494974),(-524664),(-489853),(-337946),(-281115),(-466305),(-504193),(-528769),(-535442),(-523646),(-495992),(-449917),(-251930),(-148230),(-380289),(-466305),(-500097),(-506770),(-494974),(-455037),(-363901),(-119654)] (9*r.val+c.val)
def halfCheck(r:Axis):Bool:=(List.finRange 81).all fun b=>decide (allowed b=true → halfTwo r (col b) ≤ fee1 b+7168*(single r+x b)^2)
def endCheck(a:Cell):Bool:=(List.finRange 9).all fun c=>decide (allowed a=true → (-1473147:ℤ) ≤ fee0 a+halfTwo (row a) c+7168*(y a+single c)^2)
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
theorem exactHorizontal:(List.finRange 9).all halfCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
theorem exactVertical:(List.finRange 81).all endCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
theorem forAnyTwoSeats(a b:Cell)(ha:allowed a=true)(hb:allowed b=true):(-1473147:ℤ)≤truePair a b:=by
 have z:=List.all_eq_true.mp exactHorizontal (row a) (List.mem_finRange _)
 have v:=of_decide_eq_true (List.all_eq_true.mp z b (List.mem_finRange _)) hb
 have u:=List.all_eq_true.mp exactVertical a (List.mem_finRange _)
 have w:=of_decide_eq_true (List.all_eq_true.mp u (col b) (List.mem_finRange _)) ha
 change halfTwo (row a) (col b)≤fee1 b+7168*(x a+x b)^2 at v
 change (-1473147:ℤ)≤fee0 a+halfTwo (row a) (col b)+7168*(y a+y b)^2 at w
 unfold truePair
 simp only [zero_add,mul_add]
 omega
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
open ActualStrictFirstSevenPins
theorem literalSevenPinFloor(q:Board)(h:Holds q):(-1473147:ℤ)≤bank 256 (fun _=>chargedWage) q 29:=by
 rw [actualOriginalBank q]
 exact forAnyTwoSeats (q 28) (q 57) (notOnFixedChairs q h 28 (by decide +kernel)) (notOnFixedChairs q h 57 (by decide +kernel)) 
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor29
end

section
namespace RealNineGridDual.ScalarTripleSweep
namespace GenuineDivisor32
def allowed (s:Cell):Bool:=s.val != 0 && s.val != 8 && s.val != 9 && s.val != 71 && s.val != 72 && s.val != 79 && s.val != 80
def atI (t:Array ℤ)(s:ℕ):ℤ:=t[s]?.getD 0
def fee0(s:Cell):ℤ:=atI #[0,3996,(-63216),(-59338),(-61009),(-62872),(-54735),16542,0,0,(-56839),(-25443),34957,49161,31954,(-24659),(-59742),20789,(-74189),(-25589),82022,183962,216906,182057,78075,(-31061),(-59545),(-71036),25355,178809,327919,362167,324370,179670,28119,(-57408),(-64334),50554,219185,367236,383865,365856,221534,50751,(-50878),(-62950),33561,188338,334326,361338,326786,187154,33558,(-46434),(-53362),(-21559),84577,184923,218044,182737,79276,(-17445),(-29573),17362,(-58184),(-26920),29799,46055,25577,(-25547),(-60910),0,0,18967,(-57941),(-57722),(-60063),(-61030),(-50031),0,0] s.val
def fee1(s:Cell):ℤ:=atI #[0,16384,(-50501),(-44003),(-34566),(-46985),(-43188),25080,0,0,(-43527),(-10933),50783,75525,47230,(-13347),(-46271),29499,(-65620),(-11820),96975,193964,239517,191645,90686,(-17315),(-49318),(-55600),38789,185562,330495,370620,328571,190289,44891,(-41241),(-43929),69980,235590,367174,375140,372702,236989,71664,(-31001),(-47207),47532,195740,334961,371550,326837,196659,48925,(-31945),(-42911),(-12658),96230,192915,237821,188781,88324,(-7321),(-20327),26949,(-44606),(-12207),45523,72726,41038,(-13676),(-47303),0,0,28323,(-45111),(-42141),(-33991),(-45624),(-38256),0,0] s.val
def truePair(a b:Cell):ℤ:=4096*((0+x a+x b)^2+(0+y a+y b)^2)+fee0 a+fee1 b
def rowCheck(a:Cell):Bool:=(List.finRange 81).all fun b=>decide ((allowed a=true ∧ allowed b=true) → (-105033)≤truePair a b)
theorem attained:allowed 77=true ∧ allowed 3=true ∧ truePair 77 3=(-105033):=by decide +kernel
end GenuineDivisor32
end RealNineGridDual.ScalarTripleSweep
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
open Finset
def chargedWage(i s:Cell):ℤ:=(if i=31 then fee0 s else 0)+(if i=63 then fee1 s else 0)
theorem allPrintedFees(q:Board):(∑i,chargedWage i (q i))=fee0 (q 31)+fee1 (q 63):=by
 classical
 simp [chargedWage,Finset.sum_add_distrib]
theorem exactPrintedDonors:labels 32={31,63}:=by decide +kernel
theorem actualOriginalBank(q:Board):bank 256 (fun _=>chargedWage) q 32=truePair (q 31) (q 63):=by
 have T:(Nat.totient 32:ℤ)=16:=by decide +kernel
 unfold bank scatter
 rw [allPrintedFees,exactPrintedDonors,T]
 have e0:(31:Cell)∉({63}:Finset Cell):=by decide
 simp only [Finset.sum_insert e0,Finset.sum_singleton]
 norm_num [truePair] <;> ring
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
def halfTwo(r c:Axis):ℤ:=atI #[22625,(-28222),(-45111),(-42141),(-33991),(-45624),(-38256),(-30919),45209,(-26527),(-44606),(-28727),(-25757),(-17607),(-29240),(-21872),(-47303),(-3943),(-42911),(-28222),4177,23395,31545,19912,2708,(-30919),(-20327),(-47207),3726,53329,105315,113465,101832,51860,9063,(-31945),(-43929),52878,135249,192979,220182,188494,133780,48221,(-31001),(-55600),4564,54603,103453,112890,100471,52189,(-931),(-41241),(-65620),(-27143),5451,21533,30970,18551,3037,(-29887),(-49318),(-49236),(-43527),(-34117),(-27619),(-18182),(-30601),(-26804),(-46271),(-32934),(-84),(-27143),(-50501),(-44003),(-34566),(-46985),(-43188),(-29887),16218] (9*r.val+c.val)
def halfCheck(r:Axis):Bool:=(List.finRange 81).all fun b=>decide (allowed b=true → halfTwo r (col b) ≤ fee1 b+4096*(single r+x b)^2)
def endCheck(a:Cell):Bool:=(List.finRange 9).all fun c=>decide (allowed a=true → (-105033:ℤ) ≤ fee0 a+halfTwo (row a) c+4096*(y a+single c)^2)
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
theorem exactHorizontal:(List.finRange 9).all halfCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
theorem exactVertical:(List.finRange 81).all endCheck=true:=by decide +kernel
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
theorem forAnyTwoSeats(a b:Cell)(ha:allowed a=true)(hb:allowed b=true):(-105033:ℤ)≤truePair a b:=by
 have z:=List.all_eq_true.mp exactHorizontal (row a) (List.mem_finRange _)
 have v:=of_decide_eq_true (List.all_eq_true.mp z b (List.mem_finRange _)) hb
 have u:=List.all_eq_true.mp exactVertical a (List.mem_finRange _)
 have w:=of_decide_eq_true (List.all_eq_true.mp u (col b) (List.mem_finRange _)) ha
 change halfTwo (row a) (col b)≤fee1 b+4096*(x a+x b)^2 at v
 change (-105033:ℤ)≤fee0 a+halfTwo (row a) (col b)+4096*(y a+y b)^2 at w
 unfold truePair
 simp only [zero_add,mul_add]
 omega
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
end

section
namespace RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
open ActualStrictFirstSevenPins
theorem literalSevenPinFloor(q:Board)(h:Holds q):(-105033:ℤ)≤bank 256 (fun _=>chargedWage) q 32:=by
 rw [actualOriginalBank q]
 exact forAnyTwoSeats (q 31) (q 63) (notOnFixedChairs q h 31 (by decide +kernel)) (notOnFixedChairs q h 63 (by decide +kernel)) 
end RealNineGridDual.ScalarTripleSweep.GenuineDivisor32
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid ActualStrictFirstSevenPins
theorem jointSixBankLowerBounds (q:Board)(h:Holds q)(d:ℕ)(inSet:d∈D):
 low d≤bank chart.scale (fun _=>u d) q d:=by
 simp only [D,mem_insert,mem_singleton] at inSet
 rcases inSet with e|e|e|e|e|e
 · subst d;exact ScalarTripleSweep.GenuineDivisor16.literalSevenPinFloor q h
 · subst d;exact ScalarTripleSweep.GenuineDivisor23.literalSevenPinFloor q h
 · subst d;exact ScalarTripleSweep.GenuineDivisor25.literalSevenPinFloor q h
 · subst d;exact ScalarTripleSweep.GenuineDivisor27.literalSevenPinFloor q h
 · subst d;exact ScalarTripleSweep.GenuineDivisor29.literalSevenPinFloor q h
 · subst d;exact ScalarTripleSweep.GenuineDivisor32.literalSevenPinFloor q h
theorem conditionalFirstRoom(q:Board)(h:Holds q)(menu:decide chart.exactMenu=true)(eachHybrid:∀i:Cell, hybrid i=true)(everyUnchanged:∀d∈Icc 1 40,d∉D→(chart.purse d).quickAccept chart.frame freeChairs d (chart.rate d)=true):DelacorteNinePhysical.physical q≤298863:=by
 have bound:=NamedBankUpdates.board chart D u low protectedRow protectedCol q indices (by decide +kernel)
   (held q h) (extras q h) menu (fun i s h=>hybridCorrect i s physicalFreeDomain (eachHybrid i) h)
   (fun d hd same=>by rw [Tariff.quickCorrect _ _ _ _ _ physicalFreeDomain];exact everyUnchanged d hd same) (jointSixBankLowerBounds q h)
 unfold NamedBankUpdates.patchedFloor at bound
 have four:=DelacorteNinePhysical.scorePaysTheRealSalary q
 have gap:=marginRetained
 change 256*original q≤_ at bound
 omega
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid0:List Cell:=[0,1,2,3,4,5,6,7,8]
theorem paidHybrid0:printedHybrid0.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid1:List Cell:=[9,10,11,12,13,14,15,16,17]
theorem paidHybrid1:printedHybrid1.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid2:List Cell:=[18,19,20,21,22,23,24,25,26]
theorem paidHybrid2:printedHybrid2.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid3:List Cell:=[27,28,29,30,31,32,33,34,35]
theorem paidHybrid3:printedHybrid3.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid4:List Cell:=[36,37,38,39,40,41,42,43,44]
theorem paidHybrid4:printedHybrid4.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid5:List Cell:=[45,46,47,48,49,50,51,52,53]
theorem paidHybrid5:printedHybrid5.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid6A:List Cell:=[54,55,56,57]
theorem paidHybrid6A:printedHybrid6A.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid6B:List Cell:=[58,59,60,61,62]
theorem paidHybrid6B:printedHybrid6B.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid6:List Cell:=printedHybrid6A++printedHybrid6B
theorem paidHybrid6:printedHybrid6.all hybrid=true:=by simp [printedHybrid6,paidHybrid6A,paidHybrid6B]
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid7:List Cell:=[63,64,65,66,67,68,69,70,71]
theorem paidHybrid7:printedHybrid7.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def printedHybrid8:List Cell:=[72,73,74,75,76,77,78,79,80]
theorem paidHybrid8:printedHybrid8.all hybrid=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
def allHybridRows:List Cell:=printedHybrid0++printedHybrid1++printedHybrid2++printedHybrid3++printedHybrid4++printedHybrid5++printedHybrid6++printedHybrid7++printedHybrid8
theorem hybridOwnerCover:∀a:Cell,a∈allHybridRows:=by decide +kernel
theorem entireHybridPaid:allHybridRows.all hybrid=true:=by simp [allHybridRows,paidHybrid0,paidHybrid1,paidHybrid2,paidHybrid3,paidHybrid4,paidHybrid5,paidHybrid6,paidHybrid7,paidHybrid8]
theorem eachHybrid (i:Cell):hybrid i=true:=List.all_eq_true.mp entireHybridPaid i (hybridOwnerCover i)
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant
open Finset
theorem foldBound (b d:ℤ)(l:List ℤ)(v:ℤ)(start:b≤d*v)(other:∀x∈l,b≤d*x):
 b≤d*l.foldl min v:=by
 induction l generalizing v with
 | nil => exact start
 | cons a t ih =>
   change b≤d*t.foldl min (min v a)
   apply ih
   · rcases le_total v a with h|h
     · simpa [min_eq_left h] using start
     · simpa [min_eq_right h] using other a (by simp)
   · exact fun x hx=>other x (List.mem_cons_of_mem _ hx)
theorem computeDominates (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤8*j,p j z≤d*large)
 (arc:∀j<n,∀z≤8*j,∀c:Fin 9,p (j+1) (z+c.val)≤p j z+d*get rows j c.val):
 ∀j≤n,∀z≤8*j,p j z≤d*look (compute rows large j) z:=by
 intro j
 induction j with
 | zero =>
   intro _ z hz
   have e:z=0:=by omega
   subst z
   simpa [look,compute] using origin
 | succ j ih =>
   intro hj z hz
   have h: z<8*(j+1)+1:=by omega
   let old:=compute rows large j
   let vals:List ℤ:=(List.finRange 9).map (proposed rows large j old z)
   have lower:p (j+1) z≤d*vals.foldl min large:=by
     apply foldBound _ _ _ _ (infinity _ hj _ hz)
     intro t ht
     obtain ⟨c,_,rfl⟩:=List.mem_map.mp ht
     dsimp only [proposed]
     split
     next cond =>
       obtain ⟨left,small⟩:=cond
       have rest:=ih (by omega) (z-c.val) small
       have one:=arc j (by omega) (z-c.val) small c
       rw [Nat.sub_add_cancel left] at one
       dsimp only [old]
       rw [mul_add]
       linarith
     next no => exact infinity _ hj _ hz
   simpa [vals,old,look,compute,next,h] using lower
theorem ordinaryFinalCheckOfPotentials (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(rate shift floor:ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤8*j,p j z≤d*large)
 (arc:∀j<n,∀z≤8*j,∀c:Fin 9,p (j+1) (z+c.val)≤p j z+d*get rows j c.val)
 (last:∀z≤8*n,d*floor≤d*tax rate shift z+p n z):
 finalCheck n rate shift floor large rows=true:=by
 unfold finalCheck
 apply List.all_eq_true.mpr
 intro z hz
 have bound:z≤8*n:=by have:=List.mem_range.mp hz;omega
 have h:=computeDominates rows large d n p pos origin infinity arc n (by omega) z bound
 have t:=last z bound
 apply decide_eq_true
 by_contra! deny
 have neg:=mul_lt_mul_of_pos_left deny pos
 rw [mul_add] at neg
 linarith
/-- Each row gives eight one-dimensional inequalities. There is no arc-by-arc recomputation
when a single slope lies below all actual numbered salaries. -/
def affine (a:ℤ)(g:Array ℤ)(j z:ℕ):ℤ:=a*(z:ℤ)+∑i∈range j,look g i
theorem affineArc (a d:ℤ)(g:Array ℤ)(n:ℕ)(rows:Table)
 (per:∀j<n,∀c:Fin 9,look g j+a*(c.val:ℤ)≤d*get rows j c.val):
 ∀j<n,∀z≤8*j,∀c:Fin 9,affine a g (j+1) (z+c.val)≤affine a g j z+d*get rows j c.val:=by
 intro j hj z _ c
 have h:=per j hj c
 simp only [affine,Finset.sum_range_succ,Nat.cast_add,mul_add]
 linarith
end RealPhysicalNineAxis.SelfPaid.RationalMinorant
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.ExplicitOriginalPrefix
/-- Each prefix is provided explicitly, but both adjacent entries are checked against
each actual original eight-coordinate row; no cumulative prices are trusted. -/
def pot (offset:Array ℤ)(a:ℤ)(j z:ℕ):ℤ:=look offset j+a*(z:ℤ)
def test(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Prop:=
  0<d ∧ look v 0≤0 ∧
  (∀j:Fin (n+1),look v j.val+max 0 (a*((8*j.val:ℕ):ℤ))≤d*large) ∧
  (∀j:Fin n,∀c:Fin 9,look v (j.val+1)+a*(c.val:ℤ)≤look v j.val+d*get rows j.val c.val) ∧
  (∀z:Fin (8*n+1),d*floor≤d*tax rate shift z.val+pot v a n z.val)
instance(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Decidable (test rows n d a rate shift floor large v):=by unfold test;infer_instance
theorem sound (rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ)
 (ok:test rows n d a rate shift floor large v):finalCheck n rate shift floor large rows=true:=by
 obtain ⟨hd,h0,hmax,hstep,hend⟩:=ok
 apply ordinaryFinalCheckOfPotentials rows large d n (pot v a) rate shift floor hd
 · simpa only [pot,Nat.cast_zero,mul_zero,add_zero] using h0
 · intro j hj z hz
   have base:=hmax ⟨j,by omega⟩
   have bound:a*(z:ℤ) ≤ max 0 (a*((8*j:ℕ):ℤ)):=by
    rcases le_total 0 a with ha|ha
    · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hz) ha) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)) (le_max_left _ _)
   dsimp only at base
   unfold pot
   linarith only [base,bound]
 · intro j hj z _ c
   have step:=hstep ⟨j,hj⟩ c
   dsimp only at step
   simp only [pot,Nat.cast_add,mul_add]
   linarith
 · intro z hz
   exact hend ⟨z,by omega⟩
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.ExplicitOriginalPrefix

namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
theorem physicalAxisFromPrefix(v:AxisPrices)(f:Frame)(r a:ℤ)(w:Array ℤ)
 (shift:(∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift)
 (cert:ExplicitOriginalPrefix.test v.rows v.p.unpinned.size 840 a r v.shift v.floor v.large w):v.numerics f r:=
 ⟨shift,ExplicitOriginalPrefix.sound _ _ _ _ _ _ _ _ _ cert⟩
theorem axesPaidFromTwoOriginalPrefixes(t:Tariff)(x y:AxisPrices)(f:Frame)(m d:ℕ)(r:ℤ)(same:t=.axes x y)
 (hx:x.a=false)(hy:y.a=true)(xt:x.p.truth f d)(yt:y.p.truth f d)(xn:x.numerics f r)(yn:y.numerics f r):t.quickAccept f m d r=true:=by
 rw [same];exact decide_eq_true ⟨hx,hy,xt,xn,yt,yn⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.WesternExplicitLineArrays
def h (tbl:Array (Array ℤ))(j z:ℕ):ℤ:=look (tbl[j]?.getD #[]) z
def bound(rows:Table)(n:ℕ)(rate shift floor large:ℤ)(tbl:Array (Array ℤ)):Prop:=
 h tbl 0 0≤0 ∧ (∀j:Fin (n+1),∀z:Fin (8*j.val+1),h tbl j z≤large) ∧
 (∀j:Fin n,∀z:Fin (8*j.val+1),∀c:Fin 9,h tbl (j.val+1) (z.val+c.val)≤h tbl j z+get rows j c) ∧
 (∀z:Fin (8*n+1),floor≤tax rate shift z+h tbl n z)
instance(rows:Table)(n:ℕ)(r a b l:ℤ)(tbl:Array (Array ℤ)):Decidable (bound rows n r a b l tbl):=by unfold bound;infer_instance
theorem sound (rows:Table)(n:ℕ)(rate shift floor large:ℤ)(tbl:Array (Array ℤ))
 (ok:bound rows n rate shift floor large tbl):finalCheck n rate shift floor large rows=true:=by
 obtain ⟨zero,major,step,last⟩:=ok
 apply ordinaryFinalCheckOfPotentials rows large 1 n (h tbl) rate shift floor (by decide)
 · exact zero
 · intro j hj z hz;simpa using major ⟨j,Nat.lt_succ_of_le hj⟩ ⟨z,Nat.lt_succ_of_le hz⟩
 · intro j hj z hz c;simpa using step ⟨j,hj⟩ ⟨z,Nat.lt_succ_of_le hz⟩ c
 · intro z hz;simpa using last ⟨z,by omega⟩
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.WesternExplicitLineArrays
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
theorem physicalAxisFromExactRows(v:AxisPrices)(f:Frame)(r:ℤ)(tbl:Array (Array ℤ))
 (shift:(∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift)
 (cert:WesternExplicitLineArrays.bound v.rows v.p.unpinned.size r v.shift v.floor v.large tbl):v.numerics f r:=
 ⟨shift,WesternExplicitLineArrays.sound _ _ _ _ _ _ _ cert⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
theorem oldActual1:(chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true:=by decide +kernel
theorem oldActual2:(chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true:=by decide +kernel
theorem oldActual3:(chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true:=by decide +kernel
private def coordinate4S:AxisPrices:=match bank4 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate4SCorrect:coordinate4S.numerics frame (chart.rate 4):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960),(-55050240),(-61931520),(-68812800),(-75694080),(-82575360),(-89456640),(-96337920)] (by decide +kernel) (by decide +kernel)
private def coordinate4T:AxisPrices:=match bank4 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate4TCorrect:coordinate4T.numerics frame (chart.rate 4):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960),(-55050240),(-61931520),(-68812800),(-75694080),(-82575360),(-89456640),(-96337920)] (by decide +kernel) (by decide +kernel)
theorem oldActual4:(chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate4S coordinate4T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate4SCorrect coordinate4TCorrect
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
private def coordinate5S:AxisPrices:=match bank5 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate5SCorrect:coordinate5S.numerics frame (chart.rate 5):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960),(-55050240),(-61931520),(-68812800),(-75694080),(-82575360)] (by decide +kernel) (by decide +kernel)
private def coordinate5T:AxisPrices:=match bank5 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate5TCorrect:coordinate5T.numerics frame (chart.rate 5):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960),(-55050240),(-61931520),(-68812800),(-75694080),(-82575360)] (by decide +kernel) (by decide +kernel)
theorem oldActual5:(chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate5S coordinate5T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate5SCorrect coordinate5TCorrect
private def coordinate6S:AxisPrices:=match bank6 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate6SCorrect:coordinate6S.numerics frame (chart.rate 6):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960),(-55050240)] (by decide +kernel) (by decide +kernel)
private def coordinate6T:AxisPrices:=match bank6 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate6TCorrect:coordinate6T.numerics frame (chart.rate 6):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960),(-55050240)] (by decide +kernel) (by decide +kernel)
theorem oldActual6:(chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate6S coordinate6T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate6SCorrect coordinate6TCorrect
private def coordinate7S:AxisPrices:=match bank7 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate7SCorrect:coordinate7S.numerics frame (chart.rate 7):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960),(-55050240),(-61931520),(-68812800),(-75694080)] (by decide +kernel) (by decide +kernel)
private def coordinate7T:AxisPrices:=match bank7 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate7TCorrect:coordinate7T.numerics frame (chart.rate 7):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960),(-55050240),(-61931520),(-68812800),(-75694080)] (by decide +kernel) (by decide +kernel)
theorem oldActual7:(chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate7S coordinate7T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate7SCorrect coordinate7TCorrect
theorem oldActual8:(chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
private def coordinate9S:AxisPrices:=match bank9 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate9SCorrect:coordinate9S.numerics frame (chart.rate 9):=physicalAxisFromPrefix _ _ _ 1275120 #[0,(-5100480),(-10200960),(-15301440),(-20401920),(-25502400),(-30602880),(-35703360)] (by decide +kernel) (by decide +kernel)
private def coordinate9T:AxisPrices:=match bank9 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate9TCorrect:coordinate9T.numerics frame (chart.rate 9):=physicalAxisFromPrefix _ _ _ 1275120 #[0,(-5100480),(-10200960),(-15301440),(-20401920),(-25502400),(-30602880),(-35703360)] (by decide +kernel) (by decide +kernel)
theorem oldActual9:(chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate9S coordinate9T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate9SCorrect coordinate9TCorrect
private def coordinate10S:AxisPrices:=match bank10 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate10SCorrect:coordinate10S.numerics frame (chart.rate 10):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,255,2188,14476,9664,14873,10380,12543,15164],#[0,255,2188,4808,6741,6996,7000,7255,9188,13284,16664,19284,17380,19543,22164,26260,29640],#[0,255,2188,4121,4376,4380,4635,6568,9188,11121,11376,11380,11635,13568,16188,20284,23664,21760,23923,26543,29164,33260,36640,40736,44116],#[0,255,2188,4121,4376,4380,4635,6568,9188,11121,11376,11380,11635,13568,16188,19568,23664,21760,23923,24178,26111,28044,30664,34760,34303,36236,38399,41019,43640,47736,51116,55212,58592]] (by decide +kernel) (by decide +kernel)
private def coordinate10T:AxisPrices:=match bank10 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate10TCorrect:coordinate10T.numerics frame (chart.rate 10):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,1933,3866,7962,9894,11827,12058,14221,16154],#[0,1933,3866,5799,9894,11827,12058,13991,16154,18087,20020,24115,26048,26279,28212,30375,32308],#[0,1933,3866,5799,7732,8192,10125,12058,13991,18086,20019,20250,22183,24346,26279,28212,32307,34240,34471,36404,38567,40500,44366,46529,48462],#[0,1933,3866,5799,7732,8192,10125,12058,13991,15924,20019,20250,22183,24116,26279,28212,30145,34240,34471,36404,38337,40500,42433,44366,48461,48692,50625,52558,54721,56654,60520,62683,64616]] (by decide +kernel) (by decide +kernel)
theorem oldActual10:(chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate10S coordinate10T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate10SCorrect coordinate10TCorrect
private def coordinate11S:AxisPrices:=match bank11 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate11SCorrect:coordinate11S.numerics frame (chart.rate 11):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960)] (by decide +kernel) (by decide +kernel)
private def coordinate11T:AxisPrices:=match bank11 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate11TCorrect:coordinate11T.numerics frame (chart.rate 11):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680),(-48168960)] (by decide +kernel) (by decide +kernel)
theorem oldActual11:(chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate11S coordinate11T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate11SCorrect coordinate11TCorrect
private def coordinate12S:AxisPrices:=match bank12 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate12SCorrect:coordinate12S.numerics frame (chart.rate 12):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,16086,34590,8026,8537,20825,82291,24717,41101],#[(-1),4095,3891,8025,8536,11917,12428,24716,28812,24716,25227,33253,37349,41407,49433,53529,69913]] (by decide +kernel) (by decide +kernel)
private def coordinate12T:AxisPrices:=match bank12 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate12TCorrect:coordinate12T.numerics frame (chart.rate 12):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,61440,260100,159744,196608,225280,270336,258048,262144],#[0,61440,114688,159744,196608,225280,245760,258048,262144,323584,376832,421888,458752,487424,507904,520192,524288]] (by decide +kernel) (by decide +kernel)
theorem oldActual12:(chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate12S coordinate12T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate12SCorrect coordinate12TCorrect
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
private def coordinate13S:AxisPrices:=match bank13 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate13SCorrect:coordinate13S.numerics frame (chart.rate 13):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680)] (by decide +kernel) (by decide +kernel)
private def coordinate13T:AxisPrices:=match bank13 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate13TCorrect:coordinate13T.numerics frame (chart.rate 13):=physicalAxisFromPrefix _ _ _ 1720320 #[0,(-6881280),(-13762560),(-20643840),(-27525120),(-34406400),(-41287680)] (by decide +kernel) (by decide +kernel)
theorem oldActual13:(chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate13S coordinate13T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate13SCorrect coordinate13TCorrect
private def coordinate14S:AxisPrices:=match bank14 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate14SCorrect:coordinate14S.numerics frame (chart.rate 14):=physicalAxisFromPrefix _ _ _ 2651040 #[0,(-10604160),(-21208320),(-31812480),(-42416640),(-53020800)] (by decide +kernel) (by decide +kernel)
private def coordinate14T:AxisPrices:=match bank14 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate14TCorrect:coordinate14T.numerics frame (chart.rate 14):=physicalAxisFromPrefix _ _ _ 2651040 #[0,(-10604160),(-21208320),(-31812480),(-42416640),(-53020800)] (by decide +kernel) (by decide +kernel)
theorem oldActual14:(chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate14S coordinate14T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate14SCorrect coordinate14TCorrect
private def coordinate15S:AxisPrices:=match bank15 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate15SCorrect:coordinate15S.numerics frame (chart.rate 15):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,19011,22732,34624,30924,39116,30924,31299,24661],#[0,19011,12202,31213,30924,39116,30924,31299,23107,42118,36863,57731,54031,62223,54031,54406,47768],#[0,8192,12202,20394,29370,39116,30924,31299,23107,31299,35309,45055,54031,62223,54031,54406,46214,55960,59970,80838,77138,85330,77138,77513,70875]] (by decide +kernel) (by decide +kernel)
private def coordinate15T:AxisPrices:=match bank15 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate15TCorrect:coordinate15T.numerics frame (chart.rate 15):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,16679,20400,35020,34506,40794,28592,28967,31105],#[0,9254,14106,29654,34506,40794,26458,21059,20544,37223,40944,55564,55050,49651,49136,49511,51649],#[0,5914,14106,20020,28212,36784,26458,21059,20544,26458,34650,46858,55050,49651,47002,41603,41088,57563,61488,76108,75594,70195,69680,70055,72193]] (by decide +kernel) (by decide +kernel)
theorem oldActual15:(chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate15S coordinate15T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate15SCorrect coordinate15TCorrect
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
private def coordinate17S:AxisPrices:=match bank17 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate17SCorrect:coordinate17S.numerics frame (chart.rate 17):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,2048,5029,6144,9125,10240,13221,15269,17317],#[0,2048,4096,6144,8192,10240,12288,14336,16384,19365,20480,23461,24576,27557,29605,31653,55112],#[0,2048,4096,6144,8192,10240,12288,14336,16384,18432,20480,22528,24576,26624,28672,30720,33701,34816,37797,38912,41893,43941,45989,69448,243919],#[0,2048,4096,6144,8192,10240,12288,14336,16384,18432,20480,22528,24576,26624,28672,30720,33701,34816,37797,38912,41893,43941,45989,48037,50085,52133,55114,56229,59210,61258,63306,86765,261236]] (by decide +kernel) (by decide +kernel)
private def coordinate17T:AxisPrices:=match bank17 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate17TCorrect:coordinate17T.numerics frame (chart.rate 17):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,2981,5962,7077,10058,11173,14154,58670,18250],#[0,2981,4096,7077,10058,11173,14154,15269,18250,21231,22346,25327,26442,29423,32404,33519,98330],#[0,2981,4096,7077,10058,11173,14154,15269,18250,19365,22346,25327,26442,29423,30538,33519,36500,37615,40596,41711,44692,47673,48788,113599,287495],#[0,2981,4096,7077,10058,11173,14154,15269,18250,19365,22346,25327,26442,29423,30538,33519,36500,37615,40596,41711,44692,47673,48788,51769,54562,55865,58846,59961,62942,65923,67038,131849,305745]] (by decide +kernel) (by decide +kernel)
theorem oldActual17:(chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate17S coordinate17T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate17SCorrect coordinate17TCorrect
private def coordinate18S:AxisPrices:=match bank18 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate18SCorrect:coordinate18S.numerics frame (chart.rate 18):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-1628),(-7772),10660,16804,12115,10819,16963,23107],#[0,(-1628),(-7772),(-1628),4516,3220,(-1470),16962,23106,16962,15335,23265,29409,35222,33926,40070,46214]] (by decide +kernel) (by decide +kernel)
private def coordinate18T:AxisPrices:=match bank18 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate18TCorrect:coordinate18T.numerics frame (chart.rate 18):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,691,(-6000),(-12144),(-18288),(-12080),6352,12496,18640],#[0,691,(-6000),(-12144),(-18288),(-12144),(-5936),12496,18640,12496,6352,208,352,6560,24992,31136,37280]] (by decide +kernel) (by decide +kernel)
theorem oldActual18:(chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate18S coordinate18T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate18SCorrect coordinate18TCorrect
private def coordinate19S:AxisPrices:=match bank19 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate19SCorrect:coordinate19S.numerics frame (chart.rate 19):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,8192,4096,12288,11813,16384,12288,20480,20005],#[0,(-4096),4096,0,8192,7717,12288,8192,16384,15909,22053,20005,24576,24101,32293,31818,51944],#[0,(-4096),(-4571),0,(-475),7717,3621,8192,7717,15909,11813,20005,15909,24101,20005,28197,27722,32293,31818,36389,35914,44106,43631,63757,175280],#[0,(-4096),(-4571),(-5046),(-475),(-950),3621,3146,7717,7242,11813,11338,15909,15434,20005,19530,27722,23626,31818,27722,35914,31818,40010,39535,44106,43631,48202,47727,55919,55444,63636,83762,195285]] (by decide +kernel) (by decide +kernel)
private def coordinate19T:AxisPrices:=match bank19 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate19TCorrect:coordinate19T.numerics frame (chart.rate 19):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,8192,4096,12288,8336,16384,12288,20480,16528],#[0,(-4096),4096,0,8192,4240,12288,8192,16384,12432,20480,16672,24576,20624,28816,24864,49753],#[0,(-4096),(-8048),0,(-3952),4240,144,8192,4240,12432,8336,16528,12432,20624,16528,24720,20768,28816,24864,32912,28960,37152,33200,41392,66281],#[0,(-4096),(-8048),(-12000),(-3952),(-7904),144,(-3808),4240,288,8336,4384,12432,8480,16528,12576,20768,16672,24864,20768,28960,24864,33056,29104,37152,33200,41248,37296,45488,41536,49728,57920,82809]] (by decide +kernel) (by decide +kernel)
theorem oldActual19:(chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate19S coordinate19T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate19SCorrect coordinate19TCorrect
theorem oldActual20:(chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
private def coordinate21S:AxisPrices:=match bank21 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate21SCorrect:coordinate21S.numerics frame (chart.rate 21):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,31379,68243,108768,105187,115427,76435,43667,24661],#[0,29824,61203,97867,105187,115427,76435,39571,23107,54485,91149,131875,128294,116006,83238,64232,47768],#[0,29824,61203,91344,105187,114595,76435,39571,23107,52931,84310,116005,128294,116006,83238,62678,46214,77592,109288,154982,151401,139113,106345,87339,70875]] (by decide +kernel) (by decide +kernel)
private def coordinate21T:AxisPrices:=match bank21 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate21TCorrect:coordinate21T.numerics frame (chart.rate 21):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,39287,76151,111331,108768,117104,84343,51575,33271],#[0,20329,59616,96480,108768,117104,62199,41248,16736,53600,92887,128067,125504,113774,92823,68311,50007],#[0,20329,43081,79945,108768,106255,62199,41248,16736,37065,76352,113216,125504,113216,78935,57984,33472,70336,109623,144803,142240,130510,109559,85047,66743]] (by decide +kernel) (by decide +kernel)
theorem oldActual21:(chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate21S coordinate21T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate21SCorrect coordinate21TCorrect
private def coordinate22S:AxisPrices:=match bank22 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate22SCorrect:coordinate22S.numerics frame (chart.rate 22):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,12583,43303,67879,78119,68275,51495,24871,27429],#[0,12583,43303,49307,59547,62105,51495,24871,8857,21440,52160,76736,86976,77132,60352,33728,36286],#[0,12583,37159,49307,59547,62105,51495,24871,8857,21440,46016,76736,86976,76736,50112,33728,36286,48869,79589,104165,102373,85593,58969,61157,63715]] (by decide +kernel) (by decide +kernel)
private def coordinate22T:AxisPrices:=match bank22 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate22TCorrect:coordinate22T.numerics frame (chart.rate 22):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,10240,40960,65536,72345,65536,49152,22528,30554],#[0,10240,40960,62105,72345,63783,49152,22528,27123,37363,68083,92659,86311,90184,63560,49651,57677],#[0,7988,18228,48948,59188,63783,49152,22528,13965,24205,45351,76070,86310,76071,49447,36493,41088,51328,82048,106624,100276,90479,76570,63616,71642]] (by decide +kernel) (by decide +kernel)
theorem oldActual22:(chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate22S coordinate22T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate22SCorrect coordinate22TCorrect
theorem oldActual24:(chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
private def coordinate26S:AxisPrices:=match bank26 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate26SCorrect:coordinate26S.numerics frame (chart.rate 26):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,10611,47475,71540,81996,84339,55667,22899,25241],#[0,10611,21222,55156,65766,67955,55667,22899,8857,19468,56332,80397,90853,93196,60428,31756,34098],#[0,10611,21222,43455,65766,67955,55667,22899,8857,19468,41701,78565,90853,78566,45798,31756,33944,44555,81419,105483,103141,83327,54655,56843,59185]] (by decide +kernel) (by decide +kernel)
private def coordinate26T:AxisPrices:=match bank26 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate26TCorrect:coordinate26T.numerics frame (chart.rate 26):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,12288,49152,96332,80243,69632,57344,24576,33271],#[0,12288,49152,67955,80243,69632,57344,24576,27123,39411,76275,101226,94208,96755,77824,51699,60394],#[0,5645,17933,54797,67085,69632,57344,24576,13965,26253,45056,81920,94208,81920,49152,38541,41088,53376,90240,115191,108173,102400,76275,65664,74359]] (by decide +kernel) (by decide +kernel)
theorem oldActual26:(chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate26S coordinate26T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate26SCorrect coordinate26TCorrect
private def coordinate28S:AxisPrices:=match bank28 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate28SCorrect:coordinate28S.numerics frame (chart.rate 28):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-8354),(-37121),(-17688),(-55519),(-18655),(-6367),(-18655),(-6367)],#[0,(-8354),(-37121),(-24833),(-55519),(-43231),(-55519),(-18655),(-6367),(-18655),(-43488),(-37053),(-61886),(-25022),(-12734),(-25022),(-12734)]] (by decide +kernel) (by decide +kernel)
private def coordinate28T:AxisPrices:=match bank28 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate28TCorrect:coordinate28T.numerics frame (chart.rate 28):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-12288),(-8449),1051,(-15870),(-3582),(-10833),5551,17839],#[0,(-12288),(-8449),1051,(-15870),(-3582),(-10833),5551,17838,5551,9390,14257,1969,14257,7006,23390,35678]] (by decide +kernel) (by decide +kernel)
theorem oldActual28:(chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate28S coordinate28T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate28SCorrect coordinate28TCorrect
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
theorem oldActual30:(chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true:=by decide +kernel
private def coordinate31S:AxisPrices:=match bank31 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate31SCorrect:coordinate31S.numerics frame (chart.rate 31):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,30720,922,(-25702),(-14933),(-21606),9114,62226,92946],#[0,30720,922,(-25702),(-14933),(-21606),9114,62226,92946,63148,36524,47293,40620,71340,124452,155172,453063]] (by decide +kernel) (by decide +kernel)
private def coordinate31T:AxisPrices:=match bank31 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate31TCorrect:coordinate31T.numerics frame (chart.rate 31):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,30720,922,(-25702),(-14933),(-21606),9114,62226,92946],#[0,30720,922,(-25702),(-14933),(-21606),9114,62226,92946,63148,36524,47293,40620,71340,124452,155172,458091]] (by decide +kernel) (by decide +kernel)
theorem oldActual31:(chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate31S coordinate31T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate31SCorrect coordinate31TCorrect
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
private def coordinate33S:AxisPrices:=match bank33 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate33SCorrect:coordinate33S.numerics frame (chart.rate 33):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-20480),(-28233),(-69446),(-89926),(-64953),(-20041),439,25241],#[0,(-20480),(-28233),(-69446),(-89926),(-69446),(-44473),439,20919,439,(-28047),(-48527),(-69007),(-44034),878,21358,46160]] (by decide +kernel) (by decide +kernel)
private def coordinate33T:AxisPrices:=match bank33 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate33TCorrect:coordinate33T.numerics frame (chart.rate 33):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-20480),(-28233),(-69049),(-89529),(-63276),(-20041),439,31105],#[0,(-20480),(-28233),(-69049),(-89529),(-69049),(-42796),439,20919,439,(-27650),(-48130),(-68610),(-42357),878,21358,52024]] (by decide +kernel) (by decide +kernel)
theorem oldActual33:(chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate33S coordinate33T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate33SCorrect coordinate33TCorrect
private def coordinate34S:AxisPrices:=match bank34 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate34SCorrect:coordinate34S.numerics frame (chart.rate 34):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-16384),(-31835),(-15451),(-27739),(-15054),(-24844),(-8460),7924],#[0,(-16384),(-31835),(-15451),(-27739),(-15054),(-24844),(-8460),7924,(-8460),(-23911),(-7527),(-19815),(-7130),(-16920),(-536),15848]] (by decide +kernel) (by decide +kernel)
private def coordinate34T:AxisPrices:=match bank34 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate34TCorrect:coordinate34T.numerics frame (chart.rate 34):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-11721),(-26239),(-10520),13515,(-10520),(-19913),(-3529),12855],#[0,(-11721),(-26239),(-10520),5864,(-10520),(-19913),(-3529),12855,(-3529),(-13384),2335,14056,2335,(-7058),9326,25710]] (by decide +kernel) (by decide +kernel)
theorem oldActual34:(chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate34S coordinate34T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate34SCorrect coordinate34TCorrect
private def coordinate35S:AxisPrices:=match bank35 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate35SCorrect:coordinate35S.numerics frame (chart.rate 35):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-24576),(-49152),(-122880),(-98304),(-64953),(-40377),(-15945),17632],#[0,(-24576),(-49152),(-122880),(-98304),(-73872),(-49296),(-15945),8631,(-15945),(-89673),(-114249),(-89673),(-56322),(-31746),(-7314),26263]] (by decide +kernel) (by decide +kernel)
private def coordinate35T:AxisPrices:=match bank35 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate35TCorrect:coordinate35T.numerics frame (chart.rate 35):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-24576),(-49152),(-73728),(-147456),(-114249),(-40521),(-15945),27123],#[0,(-24576),(-49152),(-73728),(-147456),(-122880),(-89673),(-15945),8631,(-15945),(-89673),(-114249),(-138825),(-105618),(-31890),(-7314),35754]] (by decide +kernel) (by decide +kernel)
theorem oldActual35:(chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate35S coordinate35T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate35SCorrect coordinate35TCorrect
theorem oldActual36:(chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
private def coordinate37S:AxisPrices:=match bank37 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate37SCorrect:coordinate37S.numerics frame (chart.rate 37):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,36864,922,12424,(-9711),(-4096),9114,45978,82842],#[0,36864,922,12424,(-9711),(-4096),9114,45978,82842,46900,58402,36267,41882,55092,91956,128820,340695]] (by decide +kernel) (by decide +kernel)
private def coordinate37T:AxisPrices:=match bank37 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate37TCorrect:coordinate37T.numerics frame (chart.rate 37):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,36864,0,12424,(-9711),16520,9114,45978,82842],#[0,36864,0,12424,(-9711),16520,9114,45978,82842,45978,58402,36267,62498,55092,91956,128820,345723]] (by decide +kernel) (by decide +kernel)
theorem oldActual37:(chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate37S coordinate37T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate37SCorrect coordinate37TCorrect
private def coordinate38S:AxisPrices:=match bank38 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate38SCorrect:coordinate38S.numerics frame (chart.rate 38):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-17993),(-36425),(-19747),(-37782),(-15254),(-27795),(-9326),9106],#[0,(-17993),(-36425),(-19747),(-37782),(-19313),(-27795),(-9326),9106,(-9326),(-27319),(-10683),(-28676),(-6148),(-18689),(-220),18212]] (by decide +kernel) (by decide +kernel)
private def coordinate38T:AxisPrices:=match bank38 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate38TCorrect:coordinate38T.numerics frame (chart.rate 38):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-16312),(-34305),(-15873),(-32628),(-10244),(-26113),(-4168),14264],#[0,(-16312),(-34305),(-15873),(-32628),(-10683),(-26113),(-4168),14264,(-3729),(-20041),(-2052),(-18364),4020,(-11849),10096,28528]] (by decide +kernel) (by decide +kernel)
theorem oldActual38:(chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate38S coordinate38T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate38SCorrect coordinate38TCorrect
private def coordinate39S:AxisPrices:=match bank39 with | .axes x y=>x | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate39SCorrect:coordinate39S.numerics frame (chart.rate 39):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-22233),(-46809),(-77457),(-62607),(-60563),13388,(-1315),25241],#[0,(-22233),(-46809),(-77457),(-62607),(-60563),(-35987),(-1315),23261,(-1314),(-31962),(-54196),(-39346),(-37302),36649,21946,48502]] (by decide +kernel) (by decide +kernel)
private def coordinate39T:AxisPrices:=match bank39 with | .axes x y=>y | _=>⟨⟨#[],#[],#[]⟩,false,#[],0,0,0⟩
private theorem coordinate39TCorrect:coordinate39T.numerics frame (chart.rate 39):=physicalAxisFromExactRows _ _ _ #[#[0],#[0,(-24576),(-49152),(-64659),(-132613),(-58885),(-28233),(-3657),43507],#[0,(-24576),(-49152),(-64659),(-132613),(-108037),(-77385),(-3657),20919,(-3657),(-62542),(-87118),(-111694),(-37966),(-7314),17262,64426]] (by decide +kernel) (by decide +kernel)
theorem oldActual39:(chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true:=axesPaidFromTwoOriginalPrefixes _ coordinate39S coordinate39T _ _ _ _ rfl rfl rfl (by decide +kernel) (by decide +kernel) coordinate39SCorrect coordinate39TCorrect
theorem oldActual40:(chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid
theorem everyUnchanged(d:ℕ)(inRange:d∈Icc 1 40)(same:d∉D)(seats:chart.frame.matches freeChairs):(chart.purse d).accept chart.frame d (chart.rate d)=true:=by
 rw [Tariff.quickCorrect _ chart.frame freeChairs _ _ seats]
 obtain ⟨leD,hiD⟩:=mem_Icc.mp inRange
 interval_cases d
 · exact oldActual1
 · exact oldActual2
 · exact oldActual3
 · exact oldActual4
 · exact oldActual5
 · exact oldActual6
 · exact oldActual7
 · exact oldActual8
 · exact oldActual9
 · exact oldActual10
 · exact oldActual11
 · exact oldActual12
 · exact oldActual13
 · exact oldActual14
 · exact oldActual15
 · exact (same (by decide +kernel)).elim
 · exact oldActual17
 · exact oldActual18
 · exact oldActual19
 · exact oldActual20
 · exact oldActual21
 · exact oldActual22
 · exact (same (by decide +kernel)).elim
 · exact oldActual24
 · exact (same (by decide +kernel)).elim
 · exact oldActual26
 · exact (same (by decide +kernel)).elim
 · exact oldActual28
 · exact (same (by decide +kernel)).elim
 · exact oldActual30
 · exact oldActual31
 · exact (same (by decide +kernel)).elim
 · exact oldActual33
 · exact oldActual34
 · exact oldActual35
 · exact oldActual36
 · exact oldActual37
 · exact oldActual38
 · exact oldActual39
 · exact oldActual40
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset
def listedFor (c:Sheet)(i:Cell):List Nat:=(c.menu[i.val]?.getD #[]).toList
/-- Check only the 81×40 atomic facts. Avoid constructing and repeatedly comparing
filtered finite sets while the kernel verifies the physical salary menu. -/
def linearMenu (c:Sheet):Bool := (List.finRange 81).all fun i=>
  (listedFor c i).all (fun d=>decide (1≤d ∧ d≤40)) &&
  (List.range 40).all (fun j=>decide ((j+1∈listedFor c i) ↔ (c.purse (j+1)).pays i=true))
theorem actualMenuFromLinearSweep (c:Sheet)(sweep:linearMenu c=true):decide c.exactMenu=true:=by
 apply decide_eq_true
 intro i
 have pair:=List.all_eq_true.mp sweep i (List.mem_finRange i)
 obtain ⟨bound,every⟩:=Bool.and_eq_true_iff.mp pair
 have small (d:ℕ)(hm:d∈listedFor c i):d∈Icc 1 40:=
  Finset.mem_Icc.mpr (of_decide_eq_true (List.all_eq_true.mp bound d hm))
 have spec (d:ℕ)(hd:d∈Icc 1 40):d∈listedFor c i ↔ (c.purse d).pays i=true:=by
  obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hd
  have item:=of_decide_eq_true (List.all_eq_true.mp every (d-1) (List.mem_range.mpr (by omega)))
  simpa only [Nat.sub_add_cancel lo] using item
 ext d
 change d ∈ (listedFor c i).toFinset ↔ _
 rw [List.mem_toFinset,Finset.mem_filter]
 constructor
 · intro h; exact ⟨small d h,(spec d (small d h)).mp h⟩
 · rintro ⟨hin,hp⟩;exact (spec d hin).mpr hp
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset
def ownerMenuAgrees (c:Sheet)(i:Cell):Bool:=
 (listedFor c i).all (fun d=>decide (1≤d ∧ d≤40)) &&
 (List.range 40).all (fun j=>decide ((j+1∈listedFor c i) ↔ (c.purse (j+1)).pays i=true))
def nineActualOwnerMenus (c:Sheet)(r:Fin 9):Bool:=
 (List.finRange 9).all fun k=>ownerMenuAgrees c (finProdFinEquiv (r,k))
theorem actualMenuFromNineRows (c:Sheet)(ok:∀r:Fin 9,nineActualOwnerMenus c r=true):
 decide c.exactMenu=true:=by
 apply actualMenuFromLinearSweep
 change (List.finRange 81).all (ownerMenuAgrees c)=true
 apply List.all_eq_true.mpr
 intro i _
 let rc:Fin 9 × Fin 9:=finProdFinEquiv.symm i
 have b:ownerMenuAgrees c (finProdFinEquiv (rc.1,rc.2))=true:=
  List.all_eq_true.mp (ok rc.1) rc.2 (List.mem_finRange _)
 change ownerMenuAgrees c (finProdFinEquiv (m:=9) (n:=9) ((finProdFinEquiv (m:=9) (n:=9)).symm i))=true at b
 simpa only [Equiv.apply_symm_apply] using b
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
theorem rowsOfNine (P:Fin 9→Prop) (h0:P 0) (h1:P 1) (h2:P 2) (h3:P 3) (h4:P 4) (h5:P 5) (h6:P 6) (h7:P 7) (h8:P 8) : ∀j,P j:=by
 intro j;fin_cases j <;> assumption
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
theorem concreteMenuRow0:nineActualOwnerMenus chart 0=true:=by decide +kernel
theorem concreteMenuRow1:nineActualOwnerMenus chart 1=true:=by decide +kernel
theorem concreteMenuRow2:nineActualOwnerMenus chart 2=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
theorem concreteMenuRow3:nineActualOwnerMenus chart 3=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
theorem concreteMenuRow4:nineActualOwnerMenus chart 4=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
theorem concreteMenuRow5:nineActualOwnerMenus chart 5=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section

end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
theorem concreteMenuRow6:nineActualOwnerMenus chart 6=true:=by decide +kernel
theorem concreteMenuRow7:nineActualOwnerMenus chart 7=true:=by decide +kernel
theorem concreteMenuRow8:nineActualOwnerMenus chart 8=true:=by decide +kernel
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
theorem allNineMenus:∀j:Fin 9,nineActualOwnerMenus chart j=true:=rowsOfNine (fun j=>nineActualOwnerMenus chart j=true) concreteMenuRow0 concreteMenuRow1 concreteMenuRow2 concreteMenuRow3 concreteMenuRow4 concreteMenuRow5 concreteMenuRow6 concreteMenuRow7 concreteMenuRow8
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
theorem menu:decide chart.exactMenu=true:=actualMenuFromNineRows chart allNineMenus
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0
end

section
namespace RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
open Finset PublicNineGrid ActualStrictFirstSevenPins
theorem originalFirstOfThreeProtected(q:Board)(h:Holds q):DelacorteNinePhysical.physical q≤298863:=by
 apply conditionalFirstRoom q h menu eachHybrid
 intro d hd same
 rw [←Tariff.quickCorrect _ chart.frame freeChairs _ _ physicalFreeDomain]
 exact everyUnchanged d hd same physicalFreeDomain
end RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended
end

section
namespace OriginalNineGridPerpendicularThresholdInvoices2
def target:Prop:=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) →
    let w := q.trans finProdFinEquiv
    w 35=72 → w 29=71 → w 39=79 → w 47=80 → score q ≤ 298863

theorem proved:target:=by
 intro q a0 b0 c0
 let w:=q.trans finProdFinEquiv
 change w 35=72 → w 29=71 → w 39=79 → w 47=80 → OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1) ≤ 298863
 intro d t f v
 have a:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a0];decide
 have b:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b0];decide
 have c:w 79=9:=by change finProdFinEquiv (q 79)=9;rw [c0];decide
 have cap:=RealNineGridDual.ReifiedOriginal.PhysicalSeatNineConditionalDivisors.TwentyAtTwoTwentyFourAtThreeStep0.Amended.originalFirstOfThreeProtected w ⟨a,b,c,t,d,f,v⟩
 change DelacorteNinePhysical.physical (q.trans finProdFinEquiv) ≤ 298863 at cap
 rw [DelacorteNinePhysical.unflatten] at cap
 exact cap
end OriginalNineGridPerpendicularThresholdInvoices2
end

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1.H2 := OriginalNineGridPerpendicularThresholdInvoices2.proved
