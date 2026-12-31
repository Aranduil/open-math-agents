import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
/- Credit: @damred with OpenAI. Four actual divisor bills on all completions of the original seven marks. Each tight two-coordinate quadratic bound is checked on two verified integer covering trees. -/
section
namespace FourPhysicalOriginalFarEdgeBills
open Finset
def rimAndExceptionalShape : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35∈({63,73}:Finset (Fin 81)) → w 39∈({1,7,9,17,63,71,73,79,80}:Finset (Fin 81)) → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∉({63,73}:Finset (Fin 81)) ∧ (w 47=1 → w 35=73 ∧ w 39=17)
def lastTwicePinned : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19=62 ∧ w 29=80
def exceptionalScore : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def tandem : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35∈({63,73}:Finset (Fin 81)) → w 39∈({7,17}:Finset (Fin 81)) → w 47∈({7,17}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def target : Prop:=∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
   q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
   q 39∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) → q 47∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) →
   298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → let w:=q.trans finProdFinEquiv
   w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∈({9,71,79,80}:Finset (Fin 81))
end FourPhysicalOriginalFarEdgeBills
end

section
namespace RealPrintedTwentyAndThirtyRemainingFarGrid
open Finset
def H1 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19∈({62,70}:Finset (Fin 81)) ∧ (w 19=62 → w 29∈({71,79,80}:Finset (Fin 81)))
def H2 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=70 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def H3 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=71 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def H4 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=79 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
end RealPrintedTwentyAndThirtyRemainingFarGrid
end

section
namespace ElevenPhysicalPinsNearBoard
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
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard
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
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
theorem trueUnpaidLabel (p:Donors)(f:Frame)(d:ℕ)(i:Cell)(good:p.truth f d)(listed:p.slot i<p.unpinned.size):i∈labels d:=by
 obtain ⟨cover,_,_,_,_,idx⟩:=good
 rw [cover]
 apply Finset.mem_union_left
 exact Finset.mem_image.mpr ⟨p.slot i,Finset.mem_range.mpr listed,((idx i ⟨_,listed⟩).2 rfl).symm⟩
theorem payerMustBeDivisorMultiple (t:Tariff)(f:Frame)(d:ℕ)(r:ℤ)(i:Cell)
 (valid:t.accept f d r=true)(paid:t.pays i=true):d∣i.val+1:=by
 suffices i∈labels d by exact (Finset.mem_filter.mp this).2
 cases t with
 | parity=>simp [Tariff.pays] at paid
 | frozen z=>simp [Tariff.pays] at paid
 | one p a=>
   obtain ⟨_,cover,_⟩:=of_decide_eq_true valid
   have e:i=a:=by simpa [Tariff.pays] using paid
   subst i
   rw [cover]
   exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,by decide,rfl⟩)
 | two p=>
   have h:p.truth f d ∧ p.numerics f r:=of_decide_eq_true valid
   rw [h.1.1]
   have e:i=p.a ∨ i=p.b:=by simpa [Tariff.pays] using paid
   rcases e with e|e
   · subst i;exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,by decide,rfl⟩)
   · subst i;exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1,by decide,rfl⟩)
 | axes x y=>
   obtain ⟨_,_,xt,_,yt,_⟩:=of_decide_eq_true valid
   have e:x.p.slot i<x.p.unpinned.size ∨ y.p.slot i<y.p.unpinned.size:=of_decide_eq_true paid
   rcases e with e|e
   · exact trueUnpaidLabel x.p f d i xt e
   · exact trueUnpaidLabel y.p f d i yt e
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
def naturalDivisors: Array (Array ℕ):=((List.finRange 81).map fun i=>
 (((List.range 40).map (fun n=>n+1)).filter (fun d=>decide (d∣i.val+1))).toArray).toArray
theorem trueUniversalMenu:∀i:Cell, (naturalDivisors[i.val]?.getD #[]).toList.toFinset =
 (Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by decide +kernel
theorem salaryFromUniversalMenu (c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors)
 (valid:∀d∈Icc 1 40,(c.purse d).accept c.frame d (c.rate d)=true):prize c.scale c.pay i s=c.salary i s:=by
 have M:c.contributors i=(Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by unfold Sheet.contributors;rw [menu];exact trueUniversalMenu i
 unfold prize Sheet.salary moment
 rw [trueMass,M,←mul_assoc]
 congr 1
 symm
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro d hd unpaid
 apply (c.purse d).nothingFromOtherTiles
 by_cases pays:(c.purse d).pays i=true
 · exact (unpaid (Finset.mem_filter.mpr ⟨hd,payerMustBeDivisorMultiple _ _ _ _ _ (valid d hd) pays⟩)).elim
 · cases h:(c.purse d).pays i <;> simp_all
theorem physicalBoundFromOneTrueMenu (c:Sheet)(m:ℕ)(goal:ℤ)(all:allPayments c m)
 (seats:c.frame.matches m)(men:c.menu=naturalDivisors)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
 (q:Board)(p:c.frame.holds q)(h:∀i,c.extra i (q i)=true):original q≤4*goal:=by
 have b:c.scale*original q≤c.total:=by
  apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>c.allows i s=true) (c.permitted q p h) c.row c.col c.low
  · intro i s ha
    rw [salaryFromUniversalMenu c i s men (everyRelevantBill c m seats all)]
    exact of_decide_eq_true (everyRelevantRow c m seats all i) s ha
  · exact genuineBillForOneDivisor c q m pos p seats all
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt b low)
 have four:original q=4*OriginalNineGridArithmetic.original q:=OriginalNineGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard
section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
def gap (c:Sheet)(i s:Cell):ℤ:=c.row i+c.col s-c.salary i s
/-- Each reference placement is a true bijection. A potential may be chosen anew for
the seat being tested; its global charges then cancel between two permutations. -/
theorem oneExactAlternativeAssignment (c:Sheet)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (eligible:∀j,0≤gap c j (q j)+v (p j)-v (q j)) :
    gap c i (q i)+v (p i)-v (q i) ≤ (∑j,c.row j)+(∑s,c.col s)-∑j,c.salary j (q j) := by
  have one:=Finset.single_le_sum (s:=(Finset.univ:Finset Cell))
    (f:=fun j=>gap c j (q j)+v (p j)-v (q j))
    (fun j _=>eligible j) (Finset.mem_univ i)
  simpa only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp,add_sub_cancel_right] using one
/-- Any individually derived excess in the physical divisor bills can be combined with
the alternate assignment price. No interpolated layouts, optimizer or integrality relaxation. -/
theorem actualAssignmentAndAllPhysicalDonorCharges (c:Sheet)(m:ℕ)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (menu:decide c.exactMenu=true)
    (legal:∀j,0≤gap c j (q j)+v (p j)-v (q j))
    (surcharge:ℕ→ℤ)
    (paid:∀d∈Icc 1 40,c.low d+surcharge d≤bank c.scale c.pay q d) :
    c.scale*original q + (gap c i (q i)+v (p i)-v (q i)) + ∑d∈Icc 1 40,surcharge d ≤ c.total := by
  have cell:=oneExactAlternativeAssignment c p q v i legal
  have join : (∑ j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
    Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
  have bills:=Finset.sum_le_sum (s:=Icc 1 40) paid
  rw [Finset.sum_add_distrib] at bills
  rw [exactPayroll,join]
  change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  omega
theorem physicalSingleSeatWithPotential (c:Sheet)(m:ℕ)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (pos:0<c.scale)(frame:c.frame.holds q)(seats:c.frame.matches m)
    (all:allPayments c m)(menu:decide c.exactMenu=true)
    (legal:∀j,0≤gap c j (q j)+v (p j)-v (q j)) :
    c.scale*original q + (gap c i (q i)+v (p i)-v (q i)) ≤ c.total := by
  have h:=actualAssignmentAndAllPhysicalDonorCharges c m p q v i menu legal (fun _=>0)
     (fun d hd=>by simpa using genuineBillForOneDivisor c q m pos frame seats all d hd)
  simpa using h
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
theorem sumOfPaidRowGapsAndActualDivisor (c:Sheet)(q:Board)(m:ℕ)
    (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
    (menu:decide c.exactMenu=true)(all:allPayments c m)(pos:0<c.scale)
    (T:Finset Cell)(d:ℕ)(hd:d∈Icc 1 40) :
    c.scale*original q + (∑i∈T,gap c i (q i)) + (bank c.scale c.pay q d-c.low d) ≤ c.total := by
  have hg (i:Cell):0≤gap c i (q i) := sub_nonneg.mpr (of_decide_eq_true
    (everyRelevantRow c m seats all i) (q i) (c.permitted q held per i))
  have sub : (∑i∈T,gap c i (q i)) ≤ ∑i,gap c i (q i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _=>hg i)
  have ex:=Finset.single_le_sum (s:=Icc 1 40) (f:=fun a=>bank c.scale c.pay q a-c.low a)
    (fun a ha=>sub_nonneg.mpr (genuineBillForOneDivisor c q m pos held seats all a ha)) hd
  have wage:(∑i,prize c.scale c.pay i (q i))=∑i,c.salary i (q i):=
    Finset.sum_congr rfl fun i _=>c.trueSalary i _ menu
  rw [Finset.sum_sub_distrib] at ex
  simp only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp] at sub
  rw [exactPayroll,wage]
  change _ ≤ ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  simp only [gap,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
theorem oneRepricedPhysicalBank (c:Sheet)(q:Board)(m d:ℕ)(dGood:d∈Icc 1 40)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(pos:0<c.scale)
 (w:Cell→Cell→ℤ)(floor:ℤ)(income:floor ≤ bank c.scale (fun _=>w) q d)
 (enough:∀i,w i (q i)≤c.pay d i (q i)+gap c i (q i)):
 c.scale*original q + (floor-c.low d) ≤ c.total:=by
 have old:=sumOfPaidRowGapsAndActualDivisor c q m held per seats menu all pos Finset.univ d dGood
 have transfer : (∑i:Cell,w i (q i))≤ ∑i:Cell,(c.pay d i (q i)+gap c i (q i)):=
  Finset.sum_le_sum (fun i _=>enough i)
 rw [Finset.sum_add_distrib] at transfer
 unfold bank at old
 change floor ≤ c.scale * scatter d q + ∑i, w i (q i) at income
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
theorem simultaneousPhysicalSeatTollsWithNaturalDivisors (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(owners:Finset Cell):
 c.scale*original q + (∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:(∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤(∑i,c.row i)+(∑s,c.col s)-∑i,c.salary i (q i):=calc
  _≤ ∑i:Cell,(c.row i+c.col (q i)-c.salary i (q i)):=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ owners) (fun j _ _=>positive j)
  _= _:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col]
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>salaryFromUniversalMenu c j (q j) menu (everyRelevantBill c m seats all)
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega

theorem oneOriginalPaidOwnerAllowsOnlyARegionWithNaturalDivisors (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(i:Cell)(P:Cell→Prop)(target:ℤ)
 (enough:target≤c.scale*original q)
 (outside:∀s,c.extra i s=true → ¬P s → c.total < target+(c.row i+c.col s-c.salary i s)):
 P (q i):=by
 by_contra neg
 have inv:=simultaneousPhysicalSeatTollsWithNaturalDivisors c q m pos held per seats menu all ({i}:Finset Cell)
 simp only [Finset.sum_singleton] at inv
 have bad:=outside (q i) (per i) neg
 omega

theorem sumOfPaidRowGapsAndActualDivisorWithNaturalDivisors (c:Sheet)(q:Board)(m:ℕ)
    (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
    (menu:c.menu=naturalDivisors)(all:allPayments c m)(pos:0<c.scale)
    (T:Finset Cell)(d:ℕ)(hd:d∈Icc 1 40) :
    c.scale*original q + (∑i∈T,gap c i (q i)) + (bank c.scale c.pay q d-c.low d) ≤ c.total := by
  have hg (i:Cell):0≤gap c i (q i) := sub_nonneg.mpr (of_decide_eq_true
    (everyRelevantRow c m seats all i) (q i) (c.permitted q held per i))
  have sub : (∑i∈T,gap c i (q i)) ≤ ∑i,gap c i (q i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _=>hg i)
  have ex:=Finset.single_le_sum (s:=Icc 1 40) (f:=fun a=>bank c.scale c.pay q a-c.low a)
    (fun a ha=>sub_nonneg.mpr (genuineBillForOneDivisor c q m pos held seats all a ha)) hd
  have wage:(∑i,prize c.scale c.pay i (q i))=∑i,c.salary i (q i):=
    Finset.sum_congr rfl fun i _=>salaryFromUniversalMenu c i _ menu (everyRelevantBill c m seats all)
  rw [Finset.sum_sub_distrib] at ex
  simp only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp] at sub
  rw [exactPayroll,wage]
  change _ ≤ ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  simp only [gap,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  omega

theorem oneRepricedPhysicalBankWithNaturalDivisors (c:Sheet)(q:Board)(m d:ℕ)(dGood:d∈Icc 1 40)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(pos:0<c.scale)
 (w:Cell→Cell→ℤ)(floor:ℤ)(income:floor ≤ bank c.scale (fun _=>w) q d)
 (enough:∀i,w i (q i)≤c.pay d i (q i)+gap c i (q i)):
 c.scale*original q + (floor-c.low d) ≤ c.total:=by
 have old:=sumOfPaidRowGapsAndActualDivisorWithNaturalDivisors c q m held per seats menu all pos Finset.univ d dGood
 have transfer : (∑i:Cell,w i (q i))≤ ∑i:Cell,(c.pay d i (q i)+gap c i (q i)):=
  Finset.sum_le_sum (fun i _=>enough i)
 rw [Finset.sum_add_distrib] at transfer
 unfold bank at old
 change floor ≤ c.scale * scatter d q + ∑i, w i (q i) at income
 omega

end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open Finset SharedBank
inductive Piece where
 | axis (which:Bool)(row:Array ℤ)
 | cell (w:Array ℤ)
 | one (r u v:ℤ)
def axisParts(v:AxisPrices)(i:Cell):List Piece:=
 let j:=v.p.slot i
 if j<v.p.unpinned.size then [.axis v.a (v.rows[j]?.getD #[])] else []
def pieces(t:Tariff)(r:ℤ)(i:Cell):List Piece:= match t with
 | .parity|.frozen _=>[]
 | .one z a=>if i=a then [.one r z.offX z.offY] else []
 | .two p=>(if i=p.a then [.cell p.wageA]else[])++(if i=p.b then [.cell p.wageB]else[])
 | .axes v w=>axisParts v i++axisParts w i
def price(s:Cell):Piece→ℤ
 | .axis a v=>v[(coordinate a s).val]?.getD 0
 | .cell w=>valueAt w s
 | .one r u v=> -(r*((u+x s)^2+(v+y s)^2))
theorem trueAxisParts (v:AxisPrices)(i s:Cell):((axisParts v i).map (price s)).sum=v.fee i s:=by
 by_cases h:v.p.slot i<v.p.unpinned.size <;> simp [axisParts,AxisPrices.fee,singleAxisDue,h,price,RealPhysicalNineAxis.get]
theorem truePieces (t:Tariff)(r:ℤ)(i s:Cell):((pieces t r i).map (price s)).sum=t.wage r i s:=by
 cases t with
 | parity=>rfl
 | frozen z=>rfl
 | one z a=>by_cases h:i=a <;> simp [pieces,Tariff.wage,singleFee,price,h]
 | two p=>
   by_cases ha:i=p.a <;> by_cases hb:i=p.b <;> simp [pieces,Tariff.wage,PairPrices.fee,twoRowFee,ha,hb,price]
   all_goals split <;> simp [price]
 | axes v w=>simp [pieces,Tariff.wage,List.map_append,List.sum_append,trueAxisParts]
def charges(c:Sheet)(i:Cell)(ds:List ℕ):List Piece:=ds.flatMap fun d=>pieces (c.purse d) (c.rate d) i
theorem trueCharges(c:Sheet)(i s:Cell)(ds:List ℕ)(h:ds.Nodup):((charges c i ds).map (price s)).sum=∑d∈ds.toFinset,c.pay d i s:=by
 induction ds with
 | nil=>simp [charges]
 | cons d t ih=>
  have ht:=List.nodup_cons.mp h
  have rest:=ih ht.2
  simpa [charges,List.map_append,List.sum_append,truePieces,ht.1,Sheet.pay] using congrArg (fun z:ℤ=>(c.purse d).wage (c.rate d) i s+z) rest
def divisorsAt(i:Cell):List ℕ:=((List.range 40).map (fun n=>n+1)).filter (fun d=>decide (d∣i.val+1))
theorem uniqueDivisors:∀i:Cell,(divisorsAt i).Nodup:=by decide +kernel
theorem actualDivisors:∀i:Cell,(divisorsAt i).toFinset=(Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by decide +kernel
theorem physicallyListed (c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors):
 c.salary i s=c.scale*fastMass i*(x s^2+y s^2)+((charges c i (divisorsAt i)).map (price s)).sum:=by
 rw [trueCharges _ _ _ _ (uniqueDivisors i),Sheet.salary]
 have ee:c.contributors i=(divisorsAt i).toFinset:=by
  unfold Sheet.contributors;rw [menu,trueUniversalMenu,actualDivisors]
 rw [ee]
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open SharedBank
def signedIndex(k:Fin 9):ℤ:=2*(k.val:ℤ)-8
def axisValue (t:Bool)(k:Fin 9):Piece→ℤ
 | .axis a row=>if a=t then row[k.val]?.getD 0 else 0
 | .cell _=>0
 | .one r u v=> -(r*((if t then v else u)+signedIndex k)^2)
def wholeCell(s:Cell):Piece→ℤ
 | .cell w=>valueAt w s
 | _=>0
theorem separateOne(k:Piece)(s:Cell):price s k=axisValue false (coordinate false s) k+
 axisValue true (coordinate true s) k+wholeCell s k:=by
 cases k with
 | axis a r=>cases a <;> simp [price,axisValue,wholeCell]
 | cell w=>simp [price,axisValue,wholeCell]
 | one r u v=>
   have ex:signedIndex (coordinate false s)=x s:=(signedIsCoordinate false s).symm
   have ey:signedIndex (coordinate true s)=y s:=(signedIsCoordinate true s).symm
   simp only [price,axisValue,wholeCell,Bool.false_eq_true,if_false,if_true,ex,ey]
   ring
def cashOnly : Piece→Option (Array ℤ)
 | .cell w=>some w
 | _=>none
def totalAt(s:Cell)(ls:List (Array ℤ)):ℤ:=(ls.map (fun x=>valueAt x s)).sum
theorem splitAll(ls:List Piece)(s:Cell):(ls.map (price s)).sum=
 (ls.map (axisValue false (coordinate false s))).sum+
 (ls.map (axisValue true (coordinate true s))).sum+totalAt s (ls.filterMap cashOnly):=by
 induction ls with
 | nil=>simp [totalAt]
 | cons x xs ih=>
  have hx:=separateOne x s
  cases x <;> simp [List.filterMap_cons,cashOnly,totalAt,List.map_cons,List.sum_cons,wholeCell] at hx ih ⊢ <;> linarith
def nine (f:Fin 9→ℤ):Array ℤ:=((List.finRange 9).map f).toArray
theorem atNine (f:Fin 9→ℤ)(k:Fin 9):(nine f)[k.val]?.getD 0=f k:=by simp [nine,List.getElem?_eq_getElem,k.isLt]
structure PhysicalRows where
 rowTariff : Array ℤ
 colTariff : Array ℤ
 exceptionallyCoupled : List (Array ℤ)
def compileOwner(c:Sheet)(i:Cell):PhysicalRows:=
 let ls:=charges c i (divisorsAt i)
 let mass:=c.scale*fastMass i
 ⟨nine (fun k=>mass*signedIndex k^2+(ls.map (axisValue false k)).sum),
  nine (fun k=>mass*signedIndex k^2+(ls.map (axisValue true k)).sum),ls.filterMap cashOnly⟩
def atSeat(p:PhysicalRows)(s:Cell):ℤ:=
 (p.rowTariff[(coordinate false s).val]?.getD 0)+(p.colTariff[(coordinate true s).val]?.getD 0)+totalAt s p.exceptionallyCoupled
theorem correctTable(c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors):c.salary i s=atSeat (compileOwner c i) s:=by
 have ex:signedIndex (coordinate false s)=x s:=(signedIsCoordinate false s).symm
 have ey:signedIndex (coordinate true s)=y s:=(signedIsCoordinate true s).symm
 rw [physicallyListed c i s menu,splitAll]
 simp only [atSeat,compileOwner,atNine,ex,ey]
 ring
def ownerPaid(c:Sheet)(m:ℕ)(i:Cell):Bool:=
 let rates:=compileOwner c i
 (List.finRange 81).all fun s=>if c.quickAllow m i s then decide (atSeat rates s≤c.row i+c.col s) else true
theorem ownerPaidIsTruePhysicalRow(c:Sheet)(m:ℕ)(i:Cell)(menu:c.menu=naturalDivisors)(paid:ownerPaid c m i=true):c.simpleRow m i=true:=by
 apply List.all_eq_true.mpr
 intro s hs
 have real:=List.all_eq_true.mp paid s hs
 simpa only [correctTable c i s menu] using real
def originalOwnerPage(c:Sheet)(m:ℕ)(j:Fin 9):Bool:=(List.finRange 9).all fun k=>ownerPaid c m (tile j k)
theorem genuineWages(c:Sheet)(m:ℕ)(j:Fin 9)(menu:c.menu=naturalDivisors)(h:originalOwnerPage c m j=true):paidOwnerPage c m j=true:=by
 apply List.all_eq_true.mpr
 intro k hk
 exact ownerPaidIsTruePhysicalRow _ _ _ menu (List.all_eq_true.mp h k hk)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
open SharedBank FactoredOwners
abbrev Id := Fin 9
def mr (s:Cell):Id:=coordinate false s
def mc (s:Cell):Id:=coordinate true s
theorem rebuilt (s:Cell):tile (mr s) (mc s)=s:=by revert s;decide +kernel
theorem px (s:Cell):signedIndex (mr s)=x s:=(signedIsCoordinate false s).symm
theorem py (s:Cell):signedIndex (mc s)=y s:=(signedIsCoordinate true s).symm

def top:ℤ:=2^60
def columnCost (rate v:ℤ)(w:Array ℤ)(b p k:Id):ℤ:=
 rate*(v+signedIndex b+signedIndex k)^2+valueAt w (tile p k)
def entry (ok:Cell→Bool)(rate v:ℤ)(w:Array ℤ)(skip:Bool)(b p k:Id):ℤ:=
 if ok (tile p k) && !(skip && b==k) then columnCost rate v w b p k else top
def floorAt (ok:Cell→Bool)(r v:ℤ)(w:Array ℤ)(skip:Bool)(b p:Id):ℤ:=
 ((List.finRange 9).map (entry ok r v w skip b p)).foldl min top
theorem isFloor (ok:Cell→Bool)(r v:ℤ)(w:Array ℤ)(skip:Bool)(b p k:Id)
 (h:ok (tile p k)=true)(apart:skip=true→b≠k):
 floorAt ok r v w skip b p ≤ columnCost r v w b p k:=by
 apply RealPhysicalNineAxis.SelfPaid.foldMinMember
 apply List.mem_map.mpr
 refine ⟨k,List.mem_finRange _,?_⟩
 cases skip with
 | false=>simp [entry,h]
 | true=>simp [entry,h,apart rfl]

def matrix (f:Id→Id→ℤ):Array (Array ℤ):=Array.ofFn fun b=>nine (f b)
def cell (a:Array (Array ℤ))(b p:Id):ℤ:=((a[b.val]?.getD #[])[p.val]?).getD 0
theorem lookup (f:Id→Id→ℤ)(b p:Id):cell (matrix f) b p=f b p:=by
 simp [matrix,cell,Array.getElem?_eq_getElem,b.isLt,atNine]

def trueBill (okA okB:Cell→Bool)(r u v lim:ℤ)(w z:Array ℤ):Bool:=
 let full:=matrix (floorAt okB r v z false)
 let apart:=matrix (floorAt okB r v z true)
 (List.finRange 81).all fun s=>if okA s then (List.finRange 9).all fun p=>
    decide (lim≤r*(u+x s+signedIndex p)^2 + valueAt w s +
     cell (if mr s=p then apart else full) (mc s) p) else true

theorem paysRows (okA okB:Cell→Bool)(r u v lim:ℤ)(w z:Array ℤ)
 (paid:trueBill okA okB r u v lim w z=true)(s:Cell):
 pairSeatRows okA okB r u v lim w z s=true:=by
 unfold pairSeatRows
 split
 next ha=>
  apply List.all_eq_true.mpr
  intro t _
  split
  next ht=>
   apply decide_eq_true
   obtain ⟨hb,hne⟩:=Bool.and_eq_true_iff.mp ht
   have ne:s≠t:=by simpa using hne
   have hg:=List.all_eq_true.mp paid s (List.mem_finRange _)
   simp only [ha,if_true] at hg
   have hp:=of_decide_eq_true (List.all_eq_true.mp hg (mr t) (List.mem_finRange _))
   have ht':okB (tile (mr t) (mc t))=true:=by simpa only [rebuilt] using hb
   by_cases same:mr s=mr t
   · have ac:mc s≠mc t:=by
       intro h
       exact ne (calc s=tile (mr s) (mc s):=(rebuilt s).symm
                      _=tile (mr t) (mc t):=by rw [same,h]
                      _=t:=rebuilt t)
     have low:=isFloor okB r v z true (mc s) (mr t) (mc t) ht' (fun _=>ac)
     simp only [same,if_pos,lookup,px] at hp
     simp only [columnCost,py,rebuilt] at low
     unfold physicalPairBill
     nlinarith only [hp,low]
   · have low:=isFloor okB r v z false (mc s) (mr t) (mc t) ht' (by simp)
     simp only [if_neg same,lookup,px] at hp
     simp only [columnCost,py,rebuilt] at low
     unfold physicalPairBill
     nlinarith only [hp,low]
  next=>rfl
 next=>rfl
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard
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
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
def bill (A s a u : ℤ) := A*(s+2*u)^2+a*u
theorem lowerAtCheckedSeat (A s a limit k z:ℤ) (hA:0≤A)(lim0:0≤z)(lim1:z≤limit)
 (left:k=0 ∨ 4*A*(s+2*k-1)+a≤0)
 (right:k=limit ∨ 0≤4*A*(s+2*k+1)+a) : bill A s a k≤bill A s a z := by
 have ident:bill A s a z-bill A s a k=(z-k)*(4*A*(s+z+k)+a):=by unfold bill;ring
 rw [←sub_nonneg,ident]
 rcases lt_trichotomy k z with lk|eq|rk
 · have one:0≤z-k-1:=by omega
   have rs:=right.resolve_left (by omega)
   have extra:=mul_nonneg (show 0≤4*A by positivity) one
   have q:0≤4*A*(s+z+k)+a:=by nlinarith only [rs,extra]
   exact mul_nonneg (by omega) q
 · simp [eq]
 · have one:0≤k-z-1:=by omega
   have ls:=left.resolve_left (by omega)
   have extra:=mul_nonneg (show 0≤4*A by positivity) one
   have q:4*A*(s+z+k)+a≤0:=by nlinarith only [ls,extra]
   exact mul_nonneg_of_nonpos_of_nonpos (by omega) q
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
def least (W:Table)(j:ℕ)(a:ℤ):ℤ :=
 ((List.range 9).map fun c=>840*get W j c-a*(c:ℤ)).foldl min (840*get W j 0)
theorem least_le (W:Table)(j:ℕ)(a:ℤ)(c:Fin 9):least W j a≤840*get W j c.val-a*(c.val:ℤ):=by
 apply foldMinMember
 exact List.mem_map.mpr ⟨c.val,List.mem_range.mpr c.isLt,rfl⟩
def balance (W:Table)(a:ℤ):ℕ→ℤ
 | 0 => 0
 | j+1 => balance W a j+least W j a
def allowance (W:Table):ℕ→ℤ
 | 0 => 0
 | j+1 => allowance W j+max 0 (840*get W j 0)
theorem allowance_mono(W:Table):Monotone (allowance W):=by
 apply monotone_nat_of_le_succ
 intro j
 have h:=le_max_left (0:ℤ) (840*get W j 0)
 simp only [allowance]
 omega
theorem balance_le(W:Table)(a:ℤ)(j:ℕ):balance W a j≤allowance W j:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  have h:=foldMinStart ((List.range 9).map fun c=>840*get W j c-a*(c:ℤ)) (840*get W j 0)
  have h':least W j a ≤ max 0 (840*get W j 0):=le_trans h (le_max_right _ _)
  exact add_le_add ih h'
def roof (W:Table)(a:ℤ)(j z:ℕ):ℤ:=balance W a j+a*(z:ℤ)
def onePoint (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ):Prop :=
 0≤r ∧ k≤8*n ∧ allowance W n + max 0 a * ((8*n:ℕ):ℤ)≤840*large ∧
 (k=0 ∨ 4*(840*r)*(s+2*(k:ℤ)-1)+a≤0) ∧
 (k=8*n ∨ 0≤4*(840*r)*(s+2*(k:ℤ)+1)+a) ∧
 840*f≤bill (840*r) s a (k:ℤ)+balance W a n
instance (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ):Decidable (onePoint W n a r s f large k):=by unfold onePoint;infer_instance
theorem certifiesAll (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ)
 (h:onePoint W n a r s f large k):finalCheck n r s f large W=true:=by
 obtain ⟨hr,_,hroof,left,right,paid⟩:=h
 apply ordinaryFinalCheckOfPotentials W large 840 n (roof W a) r s f (by decide)
 · simp [roof,balance]
 · intro j hj z hz
   have b:=le_trans (balance_le W a j) (allowance_mono W hj)
   have az: a*(z:ℤ) ≤ max 0 a*((8*n:ℕ):ℤ):=by
    calc a*(z:ℤ) ≤ max 0 a*(z:ℤ):=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
         _ ≤ max 0 a*((8*n:ℕ):ℤ):=mul_le_mul_of_nonneg_left (by exact_mod_cast (show z≤8*n by omega)) (le_max_left _ _)
   exact le_trans (add_le_add b az) hroof
 · intro j _ z _ c
   have step:=least_le W j a c
   simp only [roof,balance,Nat.cast_add,mul_add]
   linarith only [step]
 · intro z hz
   have zl:(0:ℤ)≤(z:ℤ):=by positivity
   have zu:(z:ℤ)≤((8*n:ℕ):ℤ):=by exact_mod_cast hz
   have h:=lowerAtCheckedSeat (840*r) s a ((8*n:ℕ):ℤ) (k:ℤ) (z:ℤ) (by positivity) zl zu
     (left.imp (fun e=>by exact_mod_cast e) id)
     (right.imp (fun e=>by exact_mod_cast e) id)
   unfold bill at paid h
   unfold tax roof
   nlinarith only [paid,h]
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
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
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
def minimumBill(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ):Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift ∧
 PhysicalOneCoordinate.onePoint v.rows v.p.unpinned.size a r v.shift v.floor v.large k
instance(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ):Decidable (minimumBill v f r a k):=by unfold minimumBill;infer_instance
theorem enoughAtOneSeat(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ)(h:minimumBill v f r a k):v.numerics f r:=
 ⟨h.1,PhysicalOneCoordinate.certifiesAll _ _ _ _ _ _ _ _ h.2⟩
def exactPairAtMinimum(t:Tariff)(f:Frame)(m d:ℕ)(r a b:ℤ)(k l:ℕ):Bool:=
 match t with | .axes x y=>decide (x.a=false ∧ y.a=true ∧ x.p.truth f d ∧ y.p.truth f d ∧ minimumBill x f r a k ∧ minimumBill y f r b l) | _=>false
theorem acceptsTheOriginalBank (t:Tariff)(f:Frame)(m d:ℕ)(r a b:ℤ)(k l:ℕ)
 (h:exactPairAtMinimum t f m d r a b k l=true):t.quickAccept f m d r=true:=by
 cases t with
 | parity=>simp [exactPairAtMinimum] at h
 | frozen z=>simp [exactPairAtMinimum] at h
 | one z w=>simp [exactPairAtMinimum] at h
 | two z=>simp [exactPairAtMinimum] at h
 | axes x y=>
   obtain ⟨xa,ya,xt,yt,xr,yr⟩:=of_decide_eq_true h
   exact axesPaidFromTwoOriginalPrefixes _ x y f m d r rfl xa ya xt yt (enoughAtOneSeat x f r a k xr) (enoughAtOneSeat y f r b l yr)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def actualDonorsAtNineFrame(f:Frame)(d:ℕ):Donors:=
 let ary:List Cell:=(List.finRange 81).filter fun j=>decide (d ∣ j.val+1)
 let available:=ary.filter fun i=>decide (i ∉ f.pinned)
 let frozen:=ary.filter fun i=>decide (i ∈ f.pinned)
 ⟨available.toArray,frozen.toArray,((List.finRange 81).map fun i=>available.idxOf i).toArray⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def actualMinimumCostAtSlope(rows:RealPhysicalNineAxis.Table)(j:ℕ)(a:ℤ):ℤ:=
 (List.range 9).foldl (fun best c=>min best (840*RealPhysicalNineAxis.get rows j c-a*(c:ℤ))) (840*RealPhysicalNineAxis.get rows j 0)
def actualCumulativePrefixes(rows:RealPhysicalNineAxis.Table)(n:ℕ)(a:ℤ):Array ℤ:=
 (List.range n).foldl (fun (v:Array ℤ) j=>v.push (v.back!+actualMinimumCostAtSlope rows j a)) #[0]
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
def seatEntry(l:List Cell)(i:ℕ):Cell:=l[i]?.getD 0
theorem seatEntry_eq(l:List Cell)(i:ℕ)(hi:i<l.length):seatEntry l i=l[i]:=by
 simp [seatEntry,List.getElem?_eq_getElem hi]
theorem supportOfPhysicalList(l:List Cell):supported l.length (seatEntry l)=l.toFinset:=by
 ext i
 simp only [supported,Finset.mem_image,Finset.mem_range,List.mem_toFinset]
 constructor
 · rintro ⟨j,hj,rfl⟩
   rw [seatEntry_eq _ _ hj]
   exact List.getElem_mem hj
 · intro h
   obtain ⟨j,hj,e⟩:=List.mem_iff_getElem.mp h
   exact ⟨j,hj,(seatEntry_eq _ _ hj).trans e⟩
theorem separatePhysicalList(l:List Cell)(h:l.Nodup):separate l.length (seatEntry l):=by
 intro j hj k hk eq
 have hj':j<l.length:=Finset.mem_range.mp hj
 have hk':k<l.length:=Finset.mem_range.mp hk
 exact h.getElem_inj_iff.mp (by simpa only [seatEntry_eq _ _ hj',seatEntry_eq _ _ hk'] using eq)
def physicalDonorsFromLists (u v:List Cell):Donors :=
 ⟨u.toArray,v.toArray,((List.finRange 81).map fun i=>u.idxOf i).toArray⟩
theorem trueUnpaid (u v:List Cell)(i:ℕ):(physicalDonorsFromLists u v).free i=seatEntry u i:=by simp [physicalDonorsFromLists,Donors.free,seatEntry]
theorem trueHeld (u v:List Cell)(i:ℕ):(physicalDonorsFromLists u v).frozen i=seatEntry v i:=by simp [physicalDonorsFromLists,Donors.frozen,seatEntry]
theorem trueSlot (u v:List Cell)(i:Cell):(physicalDonorsFromLists u v).slot i=u.idxOf i:=by
 simp [physicalDonorsFromLists,Donors.slot,List.getElem?_eq_getElem,i.isLt]
theorem genuinePrintedOwnerLists (f:Frame)(d:ℕ):(actualDonorsAtNineFrame f d).truth f d:=by
 let xs:List Cell:=(List.finRange 81).filter fun i=>decide (d∣i.val+1)
 let u:=xs.filter fun i=>decide (i ∉ f.pinned)
 let v:=xs.filter fun i=>decide (i ∈ f.pinned)
 change (physicalDonorsFromLists u v).truth f d
 have hu:u.Nodup:=((List.nodup_finRange 81).filter _).filter _
 have hv:v.Nodup:=((List.nodup_finRange 81).filter _).filter _
 have su:(physicalDonorsFromLists u v).unpinned.size=u.length:=by simp [physicalDonorsFromLists]
 have sv:(physicalDonorsFromLists u v).pinned.size=v.length:=by simp [physicalDonorsFromLists]
 unfold Donors.truth
 simp only [su,sv,funext (trueUnpaid u v),funext (trueHeld u v),supportOfPhysicalList,trueSlot]
 refine ⟨?_,?_,separatePhysicalList u hu,separatePhysicalList v hv,?_,?_⟩
 · ext i
   simp [labels,u,v,xs]
   tauto
 · rw [Finset.disjoint_left]
   intro i h1 h2
   simp [u,v] at h1 h2
   tauto
 · intro j hj
   have p:seatEntry v j∈v:=by rw [seatEntry_eq _ _ (Finset.mem_range.mp hj)];exact List.getElem_mem _
   simpa [v] using (List.mem_filter.mp p).2
 · intro i j
   have hj : j.val<u.length:=by simpa [physicalDonorsFromLists] using j.isLt
   rw [seatEntry_eq u j.val hj]
   constructor
   · intro eq
     subst i
     exact (List.get_idxOf hu ⟨j.val,hj⟩).symm
   · intro eq
     have hi:u.idxOf i<u.length:=by omega
     have e:u[u.idxOf i]=i:=List.idxOf_get hi
     simpa only [←eq] using e.symm
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def trueAxis (f:Frame)(d:ℕ)(v:AxisPrices):AxisPrices := {v with p:=actualDonorsAtNineFrame f d}
def canonicalPurse (t:Tariff)(f:Frame)(d:ℕ):Tariff:= match t with
 | .axes x y=>.axes (trueAxis f d x) (trueAxis f d y)
 | t=>t
abbrev Contact := (ℤ×ℕ)×(ℤ×ℕ)
def numericalPayment(x y:AxisPrices)(f:Frame)(r:ℤ)(w:Option Contact):Prop :=
 match w with
 | some ((a,k),(b,l))=>minimumBill x f r a k ∧ minimumBill y f r b l
 | none=>x.numerics f r ∧ y.numerics f r
instance (x y:AxisPrices)(f:Frame)(r:ℤ)(w:Option Contact):Decidable (numericalPayment x y f r w):=by
 cases w with | none=>unfold numericalPayment;infer_instance | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;unfold numericalPayment;infer_instance
def originalBill (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact):Bool:= match t with
 | .axes x y=>decide (x.a=false ∧ y.a=true ∧ numericalPayment (trueAxis f d x) (trueAxis f d y) f r w)
 | t=>t.quickAccept f m d r
theorem originalBillPays (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact)
 (h:originalBill t f m d r w=true):(canonicalPurse t f d).quickAccept f m d r=true:=by
 cases t with
 | parity=>exact h
 | frozen z=>exact h
 | one z w=>exact h
 | two z=>exact h
 | axes x y=>
   obtain ⟨xa,ya,Z⟩:=of_decide_eq_true h
   apply axesPaidFromTwoOriginalPrefixes _ (trueAxis f d x) (trueAxis f d y) f m d r rfl xa ya (genuinePrintedOwnerLists f d) (genuinePrintedOwnerLists f d)
   · cases w with
     | none=>exact Z.1
     | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;exact enoughAtOneSeat _ f r a k Z.1
   · cases w with
     | none=>exact Z.2
     | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;exact enoughAtOneSeat _ f r b l Z.2
def physicalContactsPage(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;originalBill (c.purse d) c.frame m d (c.rate d) (w d)
theorem allBillsFromPhysicalContacts(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)
 (same:∀(j:Fin 10)(k:Fin 4),let d:=divisor j k;canonicalPurse (c.purse d) c.frame d=c.purse d)
 (owners:∀j:Fin 9,paidOwnerPage c m j=true)
 (bills:∀j:Fin 10,physicalContactsPage c m w j=true):allPayments c m:=by
 refine ⟨owners,?_⟩
 intro j
 apply List.all_eq_true.mpr
 intro k hk
 have g:=List.all_eq_true.mp (bills j) k hk
 have got:=originalBillPays _ _ _ _ _ _ g
 simpa only [same j k] using got
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
open Finset SharedBank
def payInvoice (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact):Bool:=
 match t with
 | .two p=>decide (p.truth f d ∧
  (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
  (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
  trueBill (mb m) (mb m) r p.offX p.offY p.floor p.wageA p.wageB=true)
 | _=>originalBill t f m d r w
theorem restoreInvoice (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact)
 (h:payInvoice t f m d r w=true):originalBill t f m d r w=true:=by
 cases t with
 | parity=>exact h
 | frozen z=>exact h
 | one z w=>exact h
 | axes x y=>exact h
 | two p=>
    obtain ⟨hp,hx,hy,hz⟩:=of_decide_eq_true h
    apply decide_eq_true
    exact ⟨hp,hx,hy,paysRows _ _ _ _ _ _ _ _ hz⟩

def certificatePage(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;payInvoice (c.purse d) c.frame m d (c.rate d) (w d)
theorem restorePage (c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10)(h:certificatePage c m w j=true):
 physicalContactsPage c m w j=true:=by
 apply List.all_eq_true.mpr
 intro k hk
 exact restoreInvoice _ _ _ _ _ _ (List.all_eq_true.mp h k hk)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard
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
theorem simultaneousPhysicalSeatTolls (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(owners:Finset Cell):
 c.scale*original q + (∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:(∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤(∑i,c.row i)+(∑s,c.col s)-∑i,c.salary i (q i):=calc
  _≤ ∑i:Cell,(c.row i+c.col (q i)-c.salary i (q i)):=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ owners) (fun j _ _=>positive j)
  _= _:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col]
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
theorem oneOriginalPaidOwnerAllowsOnlyARegion (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(i:Cell)(P:Cell→Prop)(target:ℤ)
 (enough:target≤c.scale*original q)
 (outside:∀s,c.extra i s=true → ¬P s → c.total < target+(c.row i+c.col s-c.salary i s)):
 P (q i):=by
 by_contra neg
 have inv:=simultaneousPhysicalSeatTolls c q m pos held per seats menu all ({i}:Finset Cell)
 simp only [Finset.sum_singleton] at inv
 have bad:=outside (q i) (per i) neg
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual
open Finset
/-- Each overlapping divisor may make its own seat-dependent transfer at a printed label.
These transfers cancel against the same eighty-one physical owner accounts once, without
a disjointness assumption between the donor sets of different divisors. -/
theorem wholeOriginalSpatialInvoice(q:Board)(sc:ℤ)(w g:Wage)(ro co:Cell→ℤ)(lo:ℕ→ℤ)
 (rowLoss:Cell→ℤ)(bankLoss:ℕ→ℤ)
 (hrow:∀i,rowLoss i+prize sc w i (q i)≤ro i+co (q i)+(∑d∈Icc 1 40,g d i (q i)))
 (hbank:∀d∈Icc 1 40,lo d+bankLoss d+(∑i,g d i (q i))≤bank sc w q d):
 sc*original q+(∑i,rowLoss i)+(∑d∈Icc 1 40,bankLoss d)≤(∑i,ro i)+(∑s,co s)-(∑d∈Icc 1 40,lo d):=by
 have r:=Finset.sum_le_sum (s:=(univ:Finset Cell)) (fun i _=>hrow i)
 have b:=Finset.sum_le_sum (s:=Icc 1 40) hbank
 simp only [Finset.sum_add_distrib,Equiv.sum_comp q co] at r b
 have flip:(∑i:Cell,∑d∈Icc 1 40,g d i (q i))=∑d∈Icc 1 40,∑i:Cell,g d i (q i):=Finset.sum_comm
 rw [flip] at r
 rw [exactPayroll q sc w]
 omega
theorem oneCompulsoryOriginalChairPaysJointDividendLosses(q:Board)(sc:ℤ)(w g:Wage)(ro co:Cell→ℤ)(lo:ℕ→ℤ)
 (i:Cell)(miss:ℤ)(loss:ℕ→ℤ)
 (hrow:∀j,(if j=i then miss else 0)+prize sc w j (q j)≤ro j+co (q j)+(∑d∈Icc 1 40,g d j (q j)))
 (hbank:∀d∈Icc 1 40,lo d+loss d+(∑j,g d j (q j))≤bank sc w q d):
 sc*original q+miss+(∑d∈Icc 1 40,loss d)≤(∑j,ro j)+(∑s,co s)-(∑d∈Icc 1 40,lo d):=by
 simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using
  wholeOriginalSpatialInvoice q sc w g ro co lo (fun j=>if j=i then miss else 0) loss hrow hbank
end ElevenPhysicalPinsNearBoard.RealNineGridDual
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
structure PlaceBill where
 pos:ℤ×ℤ
 bill:ℤ
structure Book where
 loc:Finset (ℤ×ℤ)
 cap:ℤ×ℤ→ℤ
def Book.encloses(b:Book)(st:PlaceBill):Prop:=st.pos∈b.loc ∧ st.bill≤b.cap st.pos
def shift (x y:Cell→ℤ)(p:ℤ×ℤ)(s:Cell):ℤ×ℤ:=(p.1+x s,p.2+y s)
def takeChair (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(i s:Cell)(st:PlaceBill):PlaceBill:=
 ⟨shift x y st.pos s,st.bill+w i s⟩
def walk(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(q:Cell→Cell):(L:List Cell)→PlaceBill→PlaceBill
 | [],st=>st
 | i::xs,st=>walk x y w q xs (takeChair x y w i (q i) st)
def transfers(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell)(i:Cell)(u v:Book):Prop:=
 ∀p∈u.loc,∀s∈S i,shift x y p s∈v.loc ∧ u.cap p+w i s≤v.cap (shift x y p s)
inductive PrefixChain(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell): List Cell→Book→Book→Prop where
 | nil (u:Book):PrefixChain x y w S [] u u
 | cons {i xs u v z}:transfers x y w S i u v → PrefixChain x y w S xs v z → PrefixChain x y w S (i::xs) u z
theorem everyRealTupleFollowsPrefixBooks {x y:Cell→ℤ}{w:Cell→Cell→ℤ}{S:Cell→Finset Cell}{L:List Cell}{u z:Book}
 (chain:PrefixChain x y w S L u z)(q:Cell→Cell)(held:∀i∈L,q i∈S i)(st:PlaceBill)(start:u.encloses st):
 z.encloses (walk x y w q L st):=by
 induction chain generalizing st with
 | nil u=>exact start
 | @cons i xs u v z edge next ih=>
  have h:=edge st.pos start.1 (q i) (held i (by simp))
  have entered:v.encloses (takeChair x y w i (q i) st):=
   ⟨h.1,(add_le_add_left start.2 (w i (q i))).trans h.2⟩
  apply ih (fun a ha=>held a (by simp [ha])) _ entered
theorem trueEnd(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(q:Cell→Cell)(L:List Cell)(st:PlaceBill):
 (walk x y w q L st).pos.1=st.pos.1+(L.map (fun i=>x (q i))).sum ∧
 (walk x y w q L st).pos.2=st.pos.2+(L.map (fun i=>y (q i))).sum ∧
 (walk x y w q L st).bill=st.bill+(L.map (fun i=>w i (q i))).sum:=by
 induction L generalizing st with
 | nil=>simp [walk]
 | cons i xs ih=>
  have h:=ih (takeChair x y w i (q i) st)
  simpa only [walk,takeChair,shift,List.map_cons,List.sum_cons,add_assoc] using h
theorem genuineTwoDimensionalDividend {x y:Cell→ℤ}{w:Cell→Cell→ℤ}{S:Cell→Finset Cell}{L:List Cell}{u z:Book}
 (chain:PrefixChain x y w S L u z)(q:Cell→Cell)(held:∀i∈L,q i∈S i)(offset:ℤ×ℤ)
 (start:u.encloses ⟨offset,0⟩)(k m:ℤ)(last:∀p∈z.loc,k+z.cap p ≤ m *(p.1^2+p.2^2)):
 k+(L.map (fun i=>w i (q i))).sum≤
 m*((offset.1+(L.map (fun i=>x (q i))).sum)^2+(offset.2+(L.map (fun i=>y (q i))).sum)^2):=by
 have reach:=everyRealTupleFollowsPrefixBooks chain q held ⟨offset,0⟩ start
 have paid:=(add_le_add_right reach.2 k).trans (last _ reach.1)
 have eq:=trueEnd x y w q L ⟨offset,0⟩
 rw [eq.1,eq.2.1,eq.2.2,zero_add] at paid
 exact paid
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
structure Rectangle where
 left : ℤ
 bottom : ℤ
 width : ℕ
 height : ℕ
 vals : Array ℤ
def Rectangle.pos (r:Rectangle)(j:Fin r.width)(k:Fin r.height):ℤ×ℤ :=
 (r.left+(j.val:ℤ),r.bottom+(k.val:ℤ))
def Rectangle.salary (r:Rectangle)(p:ℤ×ℤ):ℤ :=
 r.vals[(p.1-r.left).toNat*r.height+(p.2-r.bottom).toNat]?.getD 0
noncomputable def Rectangle.book (r:Rectangle):Book where
 loc := (Icc r.left (r.left+(r.width:ℤ)-1)).product (Icc r.bottom (r.bottom+(r.height:ℤ)-1))
 cap := r.salary
theorem Rectangle.represent (r:Rectangle){p:ℤ×ℤ}(hp:p∈r.book.loc):
 ∃j k,p=r.pos j k:=by
 obtain ⟨⟨a,b⟩,⟨c,d⟩⟩:=(Finset.mem_product.mp hp).imp Finset.mem_Icc.mp Finset.mem_Icc.mp
 let j:Fin r.width:=⟨(p.1-r.left).toNat,by omega⟩
 let k:Fin r.height:=⟨(p.2-r.bottom).toNat,by omega⟩
 refine ⟨j,k,Prod.ext ?_ ?_⟩ <;> dsimp [Rectangle.pos,j,k] <;> omega
def Rectangle.within (r:Rectangle)(p:ℤ×ℤ):Prop:=
 r.left≤p.1 ∧ p.1<r.left+(r.width:ℤ) ∧ r.bottom≤p.2 ∧ p.2<r.bottom+(r.height:ℤ)
instance (r:Rectangle)(p:ℤ×ℤ): Decidable (r.within p) := by unfold Rectangle.within; infer_instance
theorem Rectangle.memOfWithin (r:Rectangle){p:ℤ×ℤ}(h:r.within p):p∈r.book.loc:=by
 obtain ⟨a,b,c,d⟩:=h
 exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a,by omega⟩,Finset.mem_Icc.mpr ⟨c,by omega⟩⟩
def atEdge (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(i:Cell)(u v:Rectangle)(j:Fin u.width)(k:Fin u.height)(s:Cell):Bool:=
 let p:=u.pos j k
 let next:=shift x y p s
 decide (v.within next ∧ u.salary p+w i s≤v.salary next)
theorem edgeFromEveryRow (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell)(i:Cell)(u v:Rectangle)(seats:List Cell)
 (subset:∀s∈S i,s∈seats)
 (rows:∀j:Fin u.width,∀k:Fin u.height,seats.all (atEdge x y w i u v j k)=true):
 transfers x y w S i u.book v.book:=by
 intro p hp s hs
 obtain ⟨j,k,rfl⟩:=u.represent hp
 have e:=List.all_eq_true.mp (rows j k) s (subset s hs)
 have h:=of_decide_eq_true e
 exact ⟨v.memOfWithin h.1,h.2⟩
theorem lowerFromEveryRow (r:Rectangle)(K M:ℤ)
 (rows:∀j:Fin r.width,∀k:Fin r.height,K+r.salary (r.pos j k) ≤ M*((r.pos j k).1^2+(r.pos j k).2^2)):
 ∀p∈r.book.loc,K+r.book.cap p ≤ M*(p.1^2+p.2^2):=by
 intro p hp
 obtain ⟨j,k,rfl⟩:=r.represent hp
 exact rows j k
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
def frame : Frame := ⟨{19,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 2402503948159932002336508
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,21,23,25,27,29,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[19,35,39,47,59,71,79],#[33,0,33,1,33,2,33,3,33,4,33,5,33,6,33,7,33,8,33,33,33,9,33,10,33,11,33,12,33,13,33,14,33,15,33,33,33,16,33,33,33,17,33,18,33,19,33,33,33,20,33,21,33,22,33,23,33,24,33,33,33,25,33,26,33,27,33,28,33,29,33,33,33,30,33,31,33,32,33,33,33]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-272),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-270),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,29,32,38,41,44,50,53,56,62,65,68,74,77,80],#[35,47,59,71],#[23,23,0,23,23,1,23,23,2,23,23,3,23,23,4,23,23,5,23,23,6,23,23,7,23,23,8,23,23,9,23,23,10,23,23,23,23,23,11,23,23,12,23,23,13,23,23,23,23,23,14,23,23,15,23,23,16,23,23,23,23,23,17,23,23,18,23,23,19,23,23,23,23,23,20,23,23,21,23,23,22]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)]],(-200),(-64),2^60⟩ ⟨dn3,true,#[#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)],#[136,102,68,34,0,(-34),(-68),(-102),(-136)]],(-196),(-204),2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,23,27,31,43,51,55,63,67,75],#[19,35,39,47,59,71,79],#[13,13,13,0,13,13,13,1,13,13,13,2,13,13,13,3,13,13,13,13,13,13,13,4,13,13,13,5,13,13,13,6,13,13,13,13,13,13,13,13,13,13,13,7,13,13,13,13,13,13,13,8,13,13,13,9,13,13,13,13,13,13,13,10,13,13,13,11,13,13,13,13,13,13,13,12,13,13,13,13,13]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164]],(-112),164,2^60⟩ ⟨dn4,true,#[#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876],#[(-876),(-657),(-438),(-219),0,219,438,657,876]],(-110),657,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,29,34,44,49,54,64,69,74],#[19,39,59,79],#[12,12,12,12,0,12,12,12,12,1,12,12,12,12,2,12,12,12,12,12,12,12,12,12,3,12,12,12,12,4,12,12,12,12,5,12,12,12,12,12,12,12,12,12,6,12,12,12,12,7,12,12,12,12,8,12,12,12,12,12,12,12,12,12,9,12,12,12,12,10,12,12,12,12,11,12,12,12,12,12,12]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)]],(-96),0,2^60⟩ ⟨dn5,true,#[#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836]],(-98),209,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,29,41,53,65,77],#[35,47,59,71],#[9,9,9,9,9,0,9,9,9,9,9,1,9,9,9,9,9,2,9,9,9,9,9,3,9,9,9,9,9,4,9,9,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,9,8,9,9,9]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)],#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)],#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)],#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)],#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)],#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)],#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)],#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)],#[2376,1782,1188,594,0,(-594),(-1188),(-1782),(-2376)]],(-88),(-4752),2^60⟩ ⟨dn6,true,#[#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920],#[(-920),(-690),(-460),(-230),0,230,460,690,920]],(-84),1380,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)],#[32,24,16,8,0,(-8),(-16),(-24),(-32)]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836],#[(-836),(-627),(-418),(-209),0,209,418,627,836]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,6719,14682,4743,17064,4826,14682,6670,138947],#[0,2022,49432,2105,1927,4387,6848,6670,9131],#[0,1178331,4921,4743,770595,536138,9048,107344,9131],#[0,2461,4921,4743,7204,7026,9048,9309,9131],#[0,41010,2283,4743,7204,7026,9048,9309,9131],#[0,2461,4921,4743,7204,7026,12935,9309,9131]],(-62),34062,2^60⟩ ⟨dn8,true,#[#[0,(-3117),27911,(-5359),6906,(-5446),27911,(-3380),133278],#[0,(-1121),(-2242),138007,97350,(-7601),(-8722),(-9843),(-12959)],#[0,(-1121),(-4238),(-3363),(-6480),(-7601),(-8722),(-11838),(-10964)],#[0,(-1121),(-2242),(-5359),(-4484),(-7601),(-8722),(-9843),(-12959)],#[0,69186,(-2242),(-3363),(-4484),97737,(-6726),(-9353),(-10964)],#[0,(-1121),(-2242),(-5359),(-4484),(-7601),(-8722),(-9843),(-12959)]],(-46),(-37759),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-544),(-408),(-272),(-136),0,136,272,408,544],#[(-544),(-408),(-272),(-136),0,136,272,408,544],#[(-544),(-408),(-272),(-136),0,136,272,408,544],#[(-544),(-408),(-272),(-136),0,136,272,408,544],#[(-544),(-408),(-272),(-136),0,136,272,408,544],#[(-544),(-408),(-272),(-136),0,136,272,408,544],#[(-544),(-408),(-272),(-136),0,136,272,408,544]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-1880),(-1410),(-940),(-470),0,470,940,1410,1880],#[(-1880),(-1410),(-940),(-470),0,470,940,1410,1880],#[(-1880),(-1410),(-940),(-470),0,470,940,1410,1880],#[(-1880),(-1410),(-940),(-470),0,470,940,1410,1880],#[(-1880),(-1410),(-940),(-470),0,470,940,1410,1880],#[(-1880),(-1410),(-940),(-470),0,470,940,1410,1880],#[(-1880),(-1410),(-940),(-470),0,470,940,1410,1880]],(-54),(-470),2^60⟩
def dn10 : Donors := ⟨#[9,29,49,69],#[19,39,59,79],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-7459),(-11170),5215,(-7223),5432,(-10752),(-7547),48599],#[0,377250,3947,567305,803,(-3293),(-7389),(-14848),(-18944)],#[0,(-4096),(-8192),(-15651),(-12271),(-11704),(-11138),(-10571),(-14667)],#[0,567,1134,4514,497346,(-3293),135895,(-14848),(-18944)]],(-32),(-41252),2^60⟩ ⟨dn10,true,#[#[0,(-3526),(-7051),9132,(-678),9105,(-6033),(-3694),59477],#[0,723916,6374,574882,607767,(-1759),(-2840),(-6365),(-9891)],#[0,(-3526),(-4607),(-7384),18912,(-12739),(-10461),(-6365),(-5034)],#[0,4096,6374,2848,508987,(-1759),154637,(-6365),(-9891)]],(-34),(-23308),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164],#[(-164),(-123),(-82),(-41),0,41,82,123,164]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-900),(-675),(-450),(-225),0,225,450,675,900],#[(-900),(-675),(-450),(-225),0,225,450,675,900],#[(-900),(-675),(-450),(-225),0,225,450,675,900],#[(-900),(-675),(-450),(-225),0,225,450,675,900],#[(-900),(-675),(-450),(-225),0,225,450,675,900],#[(-900),(-675),(-450),(-225),0,225,450,675,900],#[(-900),(-675),(-450),(-225),0,225,450,675,900]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,253803,246124,213504,242649,225280,251946,260099,262144],#[0,61440,998525,1007043,196608,225280,475932,258048,262144]],(-32),524288,2^60⟩ ⟨dn12,true,#[#[0,214476,225191,184319,209002,184320,229320,217088,229797],#[0,107058,81920,228589,330118,265596,156069,176549,229797]],(-28),377253,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,20158,81,5489,163,5473,244,20995,496735],#[0,41,81,122,163,35684,244,285,325],#[0,41,81,122,163,203,19944,285,325],#[0,41,81,122,163,203,28365,61578,325],#[0,41,81,14944,43697,15162,244,285,17922],#[0,41,81,305522,411672,12532,244,285,325]],(-48),974,2^60⟩ ⟨dn13,true,#[#[0,21003,504,5972,1007,6423,1379,21840,502781],#[0,252,504,755,1007,36352,1379,1631,11615],#[0,120,372,624,40092,1127,52719,1499,1751],#[0,252,504,755,1007,1127,45306,1657,1883],#[0,146,372,16263,44922,16196,1379,1499,23479],#[0,252,504,755,1007,307758,1379,1631,1883]],(-48),5384,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-3511),2448,17566,46319,17783,2866,(-3278),14370],#[0,21534,(-666),27560,5433,9010,2866,39495,(-2816)],#[0,(-1129),4831,4971,244555,2403,2866,(-3278),2681],#[0,5959,6099,12059,8547,9010,2866,25783,3950],#[0,(-6144),(-185),379044,5915,2403,2866,(-3278),(-2335)]],(-40),(-3692),2^60⟩ ⟨dn14,true,#[#[0,(-6144),0,15903,44550,15835,1019,(-5046),16934],#[0,(-4222),1922,37845,95416,7163,1019,(-5046),(-11190)],#[0,144570,12886,19030,13307,7163,21426,(-5046),(-226)],#[0,8066,12886,19030,13307,7163,1098,(-4967),(-226)],#[0,(-3801),2343,8487,14631,383850,1098,(-5046),(-10769)]],(-40),(-9073),2^60⟩
def dn15 : Donors := ⟨#[14,29,44,74],#[59],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,7186,5021,1121,3097,11807,5472,7478,(-714)],#[0,(-8192),411496,(-4210),607869,447189,166704,(-2720),(-714)],#[0,5699,2375,55089,105827,63405,5472,60768,7846],#[0,41230,9282,61142,129340,63318,5472,13664,9454]],(-40),10229,2^60⟩ ⟨dn15,true,#[#[0,14980,13027,16584,15899,18080,14171,16283,16525],#[0,(-684),436854,7707,15899,453296,188091,4190,6371],#[0,2181,2872,54521,107646,54061,12814,56271,6371],#[0,2181,2872,54174,15899,48617,9888,11636,6371]],(-40),28640,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,98224,12337,20529,24673,28818,54888,93527,49347],#[0,4145,12337,16481,62840,28818,40897,41155,45299],#[0,4145,12337,16481,34119,28818,37010,41155,45299]],(-24),69972,2^60⟩ ⟨dn16,true,#[#[0,264202,227069,116629,157589,262629,234518,274219,304265],#[0,40960,75669,116629,168046,187635,228595,269555,304265],#[0,40960,75669,116629,157589,187635,228595,269555,304265]],(-38),682257,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,47460,(-16),(-24),(-32),(-40),(-48),48296,581380],#[0,(-8),(-16),(-24),(-32),(-40),152,(-56),46273],#[0,(-8),36842,(-24),10297,156,37037,(-56),146898],#[0,(-8),27268,(-24),(-32),(-40),(-48),(-56),(-64)]],(-32),(-128),2^60⟩ ⟨dn17,true,#[#[0,48328,418,627,837,1046,1254,49165,587450],#[0,209,419,628,837,1045,1255,1464,41494],#[0,209,418,627,10805,1046,1430,1463,152711],#[0,210,419,628,958,1047,1256,1464,1673]],(-32),3345,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-6144),(-23861),(-13569),23418,(-4082),(-18422),(-422),3897],#[0,16176,22320,163026,11323,21615,27759,21615,3897]],(-16),3897,2^60⟩ ⟨dn18,true,#[#[0,11370,(-24576),(-7322),31447,(-7823),(-6082),12477,6207],#[0,6144,7885,1741,231437,24638,18494,62,(-6082)]],(-14),62,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,19576,(-546),4862,(-328),4846,(-383),20412,496152],#[0,4802,94,5019,163,4964,(-88),4419,129],#[0,(-5052),9229,(-5107),13406,(-4890),9647,(-5140),97419],#[0,4506,(-251),4256,(-33),5155,2597,6624,(-634)]],(-32),(-1268),2^60⟩ ⟨dn19,true,#[#[0,20165,(-198),5270,261,5721,677,21002,501944],#[0,5460,459,5919,12171,6335,1335,6137,1810],#[0,(-5001),9708,(-4585),875,(-4126),11700,(-3709),90194],#[0,4803,416,5262,875,5678,19716,6137,1094]],(-32),2229,2^60⟩
def bank20 : Tariff := .frozen ⟨#[19,39,59,79],0,(-2)⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,31191,49212,87784,83412,98470,49662,31472,(-714)],#[0,25776,55600,233932,84628,244127,63582,21965,503],#[0,69826,46565,93136,141825,101451,49662,72034,503]],(-24),83914,2^60⟩ ⟨dn21,true,#[#[0,44961,63193,98947,96214,100443,64348,46264,12226],#[0,31009,47062,224321,325386,237225,58058,25949,6371],#[0,31009,47062,99910,150987,99451,64348,32239,6371]],(-24),102585,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,9735,40060,67417,77611,67536,40282,9675,60],#[0,39718,103599,66322,76057,66441,103659,39413,(-1495)],#[0,27312,57636,88356,336183,241864,57636,25595,60]],(-24),76116,2^60⟩ ⟨dn22,true,#[#[0,10240,40781,68956,100227,68856,41735,11240,27138],#[0,56873,104420,66599,88173,67557,120872,56560,(-299)],#[0,28075,58616,246098,353595,246655,77640,26822,1958]],(-24),78797,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,30485,201,(-3305),5883,(-3321),168,31322,550070],#[0,(-9204),(-16),(-3522),(-5497),(-3321),146,(-9020),223660],#[0,(-8972),28477,(-3522),8847,(-3305),28672,(-9020),123598]],(-24),(-12341),2^60⟩ ⟨dn23,true,#[#[0,30941,419,(-2870),6339,(-2451),1256,31778,555727],#[0,(-8586),418,(-2766),(-4629),(-2415),1294,(-7499),229730],#[0,(-8791),418,(-2870),9356,(-2451),1430,(-7499),129412]],(-24),(-9951),2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],(-16),2⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,(-6301),18495,(-1985),14480,(-1768),18913,(-5416),97596],#[0,16832,8509,27932,50762,24284,15064,26284,13888],#[0,6966,(-3648),15775,7452,24284,3804,37558,4389]],(-24),18868,2^60⟩ ⟨dn25,true,#[#[0,11898,36237,15265,32277,15197,37244,11729,119725],#[0,17012,6036,20379,32277,27163,32209,23695,6615],#[0,29102,6784,21126,119140,27163,6683,23695,6615]],(-24),38891,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12121,48703,87390,74769,62481,48925,12061,(-107)],#[0,49123,73795,61093,79021,61213,48925,12061,(-1495)],#[0,13778,140472,62648,74769,360886,143930,12061,60]],(-24),73274,2^60⟩ ⟨dn26,true,#[#[0,12288,49061,98448,86430,63681,50040,13262,2011],#[0,12231,74563,61291,91031,62328,50040,36400,(-379)],#[0,312756,137110,63681,464527,63681,50040,13262,2011]],(-24),75590,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,37621,77895,85548,87175,95945,77513,37036,(-1869)],#[0,1627,31123,68743,310583,217494,31123,(-10639),(-1869)],#[0,37687,77641,85548,87175,95945,77513,37113,(-1869)]],(-24),85306,2^60⟩ ⟨dn27,true,#[#[0,38501,78871,96363,99514,97338,78984,38496,10142],#[0,169175,44843,234128,99514,211747,52727,12317,10142],#[0,38756,78804,96363,99514,97338,78906,38496,10142]],(-24),109655,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,12288,0,(-12288),48376,14753,(-85),12203,2729],#[0,(-9474),2814,133212,213760,142469,2729,(-9559),2729]],(-16),2729,2^60⟩ ⟨dn28,true,#[#[0,(-11490),(-1832),(-14120),(-30638),16536,18514,7006,19294],#[0,12288,780,126904,215762,37644,21126,30784,19294]],(-16),19294,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,76876,837,(-27819),(-24025),(-27835),837,77713,668141],#[0,76876,105548,142412,130409,142576,105711,77713,381421]],(-16),106384,2^60⟩ ⟨dn29,true,#[#[0,76876,0,(-28471),(-24025),(-28020),837,77713,673342],#[0,76876,105733,141860,130409,142211,106608,77713,386622]],(-16),106384,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,55559,0,(-30704),(-22813),(-30720),0,56396,618152],#[0,56396,87116,117836,109929,118000,87279,56396,332269]],(-16),87116,2^60⟩ ⟨dn31,true,#[#[0,56396,0,(-30519),(-21977),(-30068),837,57233,624190],#[0,56396,87301,118121,109929,118472,88176,57233,337470]],(-16),87952,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-7802),(-12655),(-25268),(-41652),(-29315),(-41928),(-46781),(-54583)],#[0,(-7802),(-12655),(-25268),(-12931),(-29315),(-41928),(-46781),(-54583)]],(-16),(-54583),2^60⟩ ⟨dn32,true,#[#[0,(-16384),(-65536),(-104111),(-123331),(-172483),(-191703),(-230278),(-279430)],#[0,(-16384),(-65536),(-104111),(-112875),(-172483),(-191703),(-230278),(-279430)]],(-16),(-279430),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-40960),(-97688),(-94262),(-87445),(-40960),(-17746),2734],#[0,23214,74120,246399,96996,100422,79942,23214,2734]],(-16),2734,2^60⟩ ⟨dn33,true,#[#[0,(-20374),(-40854),(-89594),(-85168),(-89147),(-39776),(-16424),11751],#[0,209368,72723,93203,89223,93650,73170,24430,4056]],(-16),4055,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-43940),(-27556),(-33027),(-27339),(-43723),(-16473),(-89)],#[0,27468,43634,27250,32938,27467,70917,27467,(-89)]],(-16),(-89),2^60⟩ ⟨dn34,true,#[#[0,(-16384),(-43756),(-27572),(-43956),(-27599),(-42737),(-16553),(-169)],#[0,34065,77522,27429,43787,27403,77654,34105,(-169)]],(-16),(-170),2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-37976),(-83979),(-73514),(-80985),(-34334),(-21549),3027],#[0,24576,196600,84011,76541,468773,62430,27603,3027]],(-16),3026,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-37298),(-83961),(-65425),(-83968),(-20540),(-21988),2588],#[0,375975,189510,456296,68013,86549,61973,27164,2588]],(-16),2588,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,2⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,674,6082,(-15609),6065,837,37701,513441],#[0,36864,73728,85793,90174,85956,73891,37701,226721]],(-16),74565,2^60⟩ ⟨dn37,true,#[#[0,36864,0,5468,(-15609),5919,875,37701,518642],#[0,36864,73689,85241,90174,85592,74565,37701,231922]],(-16),74564,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-36864),(-18432),(-36297),(-17865),(-36297),(-17865),43],#[0,17908,36340,17908,41430,18475,36907,18475,43]],(-16),43,2^60⟩ ⟨dn38,true,#[#[0,(-18432),(-36169),(-17737),(-35755),(-17323),(-35189),(-16757),1675],#[0,18432,36864,18998,52798,19412,37844,20882,1675]],(-16),1675,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-30165),(-87972),(-82186),(-85608),(-46418),(-21842),2734],#[0,24576,63766,88342,84919,90706,66130,27310,2734]],(-16),2733,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-28857),(-87705),(-112281),(-87310),(-62734),(-20652),3924],#[0,42082,66658,397175,116205,91629,173226,28500,3924]],(-16),3924,2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,0⟩
def chart : Sheet := ⟨frame,256,#[3777776,3941616,4001619,4164166,4052332,4534738,4062572,4534439,4410814,4698456,4083134,5905901,4099734,4709456,5026136,5357363,4053137,5699857,4098405,5326848,5073683,4816553,4060097,6938979,4583800,4934831,5174709,5763965,3983963,7349288,4001559,5608312,5027016,4653632,5276232,9395200,4099823,4823765,5203997,9241600,3777776,6891400,3777776,5458467,6011724,4378079,3777776,9446400,4062572,5683985,4513325,5593567,3777776,6883081,4685770,6595027,4584990,4507038,3777776,14712832,3777776,4502942,6014954,5608312,4713379,7126403,3777776,5350682,4521345,7600716,3777776,14123008,3777776,4574246,6142872,5555781,4712394,7527630,3777776,13139968,5174709],#[0,0,(-9981),(-849149),(-1094394),(-847302),11177,1657960,0,1658259,(-552701),(-1824656),(-2474888),(-2668520),(-2474496),(-1822800),(-547600),0,(-11527),(-1825058),(-2845773),(-3310125),(-3445999),(-3309706),(-2844897),(-1822450),5,(-850515),(-2475269),(-3310342),(-3611888),(-3694832),(-3611888),(-3309505),(-2474220),(-847257),(-1107962),(-2668520),(-3446000),(-3694832),(-3777776),(-3694832),(-3445999),(-2667682),(-1090035),(-850232),(-2475105),(-3310358),(-3611888),(-3694832),(-3611888),(-3309521),(-2474018),(-836605),(-7949),(-1824671),(-2845610),(-3310157),(-3445999),(-3309706),(-2844734),(-1822320),3580,1648641,(-549770),(-1824459),(-2474984),(-2667683),(-2474633),(-1822616),0,1658023,0,0,5563,(-848974),(-1095236),(-848145),11349,1656264,4193818],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def allowedList : Array (List Cell) := #[[22,30,31,32,38,39,40,41,42,48,49,50,58],[21,22,29,38,42,47,57,58],[21,22,23,29,33,38,42,47,51,57,58,59],[13,20,24,43,56,60],[21,23,29,33,42,47,51,57,59],[12,13,14,28,34,46,52,66,68],[21,23,29,33,47,51,57,59],[11,12,13,14,15,20,24,28,34,37,43,44,46,52,56,60,65,66,67,68,69,76],[12,13,14,28,34,37,43,46,52,66,67,68],[11,12,14,15,19,25,28,34,35,44,46,52,55,61,65,66,68,69,76],[20,21,23,24,29,33,47,51,56,57,59,60],[10,16,26,35,44,53,62,64,74,75,76,77,78],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[11,12,13,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,67,68,69,76],[3,4,5,11,15,19,25,35,36,44,45,53,55,61,65,69,75,76,77],[10,11,15,16,19,25,35,44,53,55,61,64,65,69,75,76,77],[13,21,23,29,33,37,42,43,44,47,51,57,59,67,76],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,75,76,77,78],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[70],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[4,11,12,13,14,15,19,25,28,34,36,44,46,52,55,61,65,66,67,68,69,76],[13,20,21,22,23,24,29,33,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[9,10,26,35,44,53,62,71,74,75,76,77,78,79],[11,12,13,14,15,19,20,24,25,28,34,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[3,4,5,11,12,14,15,19,25,27,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,16,18,26,27,35,36,44,45,53,54,62,64,75,76,77,78],[13,21,22,23,29,33,37,38,42,43,44,47,51,57,58,59,67,76],[10,26,35,44,53,62,64,71,74,75,76,77,78,79,80],[13,20,21,22,23,24,29,33,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,75,76,77,78],[3,4,5,10,11,15,16,19,25,27,35,36,44,45,53,55,61,64,65,69,75,76,77],[11,12,14,15,19,25,28,34,44,46,52,55,61,65,66,68,69,75,76,77],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,75,76,77,78],[73],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[3,4,5,11,15,19,25,27,35,36,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,18,26,27,35,36,45,53,54,62,64,75,76,77,78],[17],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,7,9,10,18,26,27,35,36,44,45,53,54,62,63,71,75,76,77,78,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,15,16,18,19,25,26,27,35,36,45,53,54,55,61,62,64,69,75,76,77,78],[2,3,4,5,6,16,18,26,27,35,36,44,45,53,54,62,64,74,75,76,77,78],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1],[21,23,29,33,47,51,57,59],[2,3,4,5,6,10,16,18,26,27,35,36,45,53,54,62,64,75,76,77,78],[12,13,14,19,20,24,25,28,34,37,43,44,46,52,55,56,60,61,66,67,68,76],[2,3,4,5,6,16,18,26,27,35,36,45,53,54,62,64,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,7,9,10,18,26,27,35,36,44,45,53,54,62,63,71,75,76,77,78,79],[11,12,14,15,19,25,28,34,46,52,55,61,65,66,68,69],[2,9,10,18,26,27,35,36,44,45,53,54,62,63,71,74,75,76,77,78,79],[11,12,14,15,19,25,28,34,37,43,44,46,52,55,61,65,66,68,69,76],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,75,76,77,78],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,75,76,77,78],[11,12,13,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,67,68,69,76],[2,3,4,5,6,7,9,10,18,26,27,35,36,44,45,53,54,62,63,64,71,75,76,77,78,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,10,11,15,16,18,19,25,27,35,36,45,53,54,55,61,64,65,69,75,76,77],[12,13,14,19,20,24,25,28,34,37,43,44,46,52,55,56,60,61,66,67,68,76],[2,3,4,5,6,7,9,10,18,27,36,45,54,63,80],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[22,30,31,32,38,39,40,41,42,48,49,50,58],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[2,10,16,18,26,27,35,36,44,45,53,54,62,64,74,75,76,77,78],[2,3,4,5,6,10,16,18,26,27,35,36,45,53,54,62,64,75,76,77,78],[11,15,19,25,55,61,65,69],[2,3,4,5,6,7,9,10,18,26,27,35,36,44,45,53,54,62,63,64,71,75,76,77,78,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[72],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77]]
def places(i:Cell):List Cell := allowedList[i.val]?.getD []
def occupied(i:Cell):Finset Cell := (places i).toFinset
def x0(s:Cell):ℤ := ((s.val/9:ℕ):ℤ)-4
def y0(s:Cell):ℤ := ((s.val%9:ℕ):ℤ)-4
theorem coordinates(s:Cell):x s=2*x0 s ∧ y s=2*y0 s:=by constructor <;> simp only [x,y,x0,y0] <;> ring

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain0: ∀k:Fin 9,∀s:Cell,chart.allows (tile 0 k) s=true → chart.row (tile 0 k)+chart.col s-chart.salary (tile 0 k) s ≤ 12177 → s∈places (tile 0 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain1: ∀k:Fin 9,∀s:Cell,chart.allows (tile 1 k) s=true → chart.row (tile 1 k)+chart.col s-chart.salary (tile 1 k) s ≤ 12177 → s∈places (tile 1 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain2: ∀k:Fin 9,∀s:Cell,chart.allows (tile 2 k) s=true → chart.row (tile 2 k)+chart.col s-chart.salary (tile 2 k) s ≤ 12177 → s∈places (tile 2 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain3: ∀k:Fin 9,∀s:Cell,chart.allows (tile 3 k) s=true → chart.row (tile 3 k)+chart.col s-chart.salary (tile 3 k) s ≤ 12177 → s∈places (tile 3 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain4: ∀k:Fin 9,∀s:Cell,chart.allows (tile 4 k) s=true → chart.row (tile 4 k)+chart.col s-chart.salary (tile 4 k) s ≤ 12177 → s∈places (tile 4 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain5: ∀k:Fin 9,∀s:Cell,chart.allows (tile 5 k) s=true → chart.row (tile 5 k)+chart.col s-chart.salary (tile 5 k) s ≤ 12177 → s∈places (tile 5 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain6: ∀k:Fin 9,∀s:Cell,chart.allows (tile 6 k) s=true → chart.row (tile 6 k)+chart.col s-chart.salary (tile 6 k) s ≤ 12177 → s∈places (tile 6 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain7: ∀k:Fin 9,∀s:Cell,chart.allows (tile 7 k) s=true → chart.row (tile 7 k)+chart.col s-chart.salary (tile 7 k) s ≤ 12177 → s∈places (tile 7 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain8: ∀k:Fin 9,∀s:Cell,chart.allows (tile 8 k) s=true → chart.row (tile 8 k)+chart.col s-chart.salary (tile 8 k) s ≤ 12177 → s∈places (tile 8 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306049937 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
theorem row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
theorem row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
theorem row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
theorem row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
theorem row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
theorem row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
theorem row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
theorem row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
theorem row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
private theorem pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 136 135 (by decide +kernel)
private theorem pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ (-6720) (-28560) 100 98 (by decide +kernel)
private theorem pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 34440 183960 56 55 (by decide +kernel)
theorem band0 : paidDivisorPage chart freeChairs 0=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ (-6720) 175560 48 49 (by decide +kernel)
private theorem pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-498960) 193200 44 42 (by decide +kernel)
private theorem pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ (-6720) 175560 44 44 (by decide +kernel)
private theorem pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
theorem band1 : paidDivisorPage chart freeChairs 1=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 114240 394800 28 27 (by decide +kernel)
private theorem pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
private theorem pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 34440 189000 28 28 (by decide +kernel)
private theorem pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
theorem band2 : paidDivisorPage chart freeChairs 2=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := by decide +kernel
private theorem pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
private theorem pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
private theorem pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
theorem band3 : paidDivisorPage chart freeChairs 3=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay13
 · exact pay14
 · exact pay15
 · exact pay16

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
private theorem pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
private theorem pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
private theorem pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
theorem band4 : paidDivisorPage chart freeChairs 4=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay17
 · exact pay18
 · exact pay19
 · exact pay20

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
private theorem pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
private theorem pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
private theorem pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
theorem band5 : paidDivisorPage chart freeChairs 5=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay21
 · exact pay22
 · exact pay23
 · exact pay24

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
private theorem pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
private theorem pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
private theorem pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
theorem band6 : paidDivisorPage chart freeChairs 6=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay25
 · exact pay26
 · exact pay27
 · exact pay28

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
private theorem pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
private theorem pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
private theorem pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
theorem band7 : paidDivisorPage chart freeChairs 7=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay29
 · exact pay30
 · exact pay31
 · exact pay32

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
private theorem pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
private theorem pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
private theorem pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
theorem band8 : paidDivisorPage chart freeChairs 8=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay33
 · exact pay34
 · exact pay35
 · exact pay36

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
private theorem pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
private theorem pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
private theorem pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
private theorem pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
theorem band9 : paidDivisorPage chart freeChairs 9=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay37
 · exact pay38
 · exact pay39
 · exact pay40

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
open Finset PublicNineGrid
theorem menus : decide chart.exactMenu=true := by
 apply decide_eq_true
 have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
  fin_cases j
  · exact menu0 k
  · exact menu1 k
  · exact menu2 k
  · exact menu3 k
  · exact menu4 k
  · exact menu5 k
  · exact menu6 k
  · exact menu7 k
  · exact menu8 k
 intro i
 let j:Fin 9 := ⟨i.val/9,by omega⟩
 let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
 exact e ▸ test j k
theorem allBills : allPayments chart freeChairs := by
 constructor
 · intro j
   fin_cases j
   · exact row0
   · exact row1
   · exact row2
   · exact row3
   · exact row4
   · exact row5
   · exact row6
   · exact row7
   · exact row8
 · intro j
   fin_cases j
   · exact band0
   · exact band1
   · exact band2
   · exact band3
   · exact band4
   · exact band5
   · exact band6
   · exact band7
   · exact band8
   · exact band9
theorem genuinePhysicalCeiling(q:Board)(h20:q 19=70)(h36:q 35=73)(h40:q 39=17)(h48:q 47=1)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72): DelacorteNinePhysical.physical q≤298876:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({19,35,39,47,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h20
  · exact h36
  · exact h40
  · exact h48
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298876 allBills chairs menus (by decide) (by rw [total]; decide) q he (fun i=>by
     have all:∀u v:Cell,chart.extra u v=true:=by decide +kernel
     exact all i (q i))
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem improvingBoardsUseOnlyThe1331GenuineEdges(q:Board)(pins:chart.frame.holds q)(high:298865≤DelacorteNinePhysical.physical q): ∀i,q i∈occupied i:=by
 have allSeats:∀i s:Cell,chart.extra i s=true:=by decide +kernel
 have allow:=fun i=>chart.permitted q pins (fun j=>allSeats j (q j)) i
 have physical:=DelacorteNinePhysical.scorePaysTheRealSalary q
 have sc:chart.scale=256:=rfl
 have row(j k:Fin 9):∀s:Cell,chart.allows (tile j k) s=true → chart.row (tile j k)+chart.col s-chart.salary (tile j k) s ≤ 12177 → s∈places (tile j k):=by
  fin_cases j
  · exact nativeDomain0 k
  · exact nativeDomain1 k
  · exact nativeDomain2 k
  · exact nativeDomain3 k
  · exact nativeDomain4 k
  · exact nativeDomain5 k
  · exact nativeDomain6 k
  · exact nativeDomain7 k
  · exact nativeDomain8 k
 intro i
 have t:=singleChairToll chart q freeChairs (by decide) pins (fun j=>allSeats j (q j)) chairs menus allBills i
 rw [sc,total] at t
 have bound:chart.row i+chart.col (q i)-chart.salary i (q i) ≤ 12177:=by omega
 let j:Fin 9:=⟨i.val/9,by omega⟩
 let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [j,k,tile];omega)
 have hz:=row j k
 rw [e] at hz
 exact List.mem_toFinset.mpr (hz (q i) (allow i) bound)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [9,29,49,69]
def pinnedDonors : List Cell := [19,39,59,79]
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,(-2),(-2),0,0,0,(-2),0,0,0,0,0,(-1521),0,0,(-37),0,0,0,0,0,(-1),(-8123),0,0,0,0,0,0,0,0,(-213),0,(-1),0,0,0,0,0,(-3),0,0,(-2),0,0,0,0,0,(-1266),0,0,0,(-334),(-43),0,(-1),(-321),0,0,0,0,0,0,(-2),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-506387),0,0,0,0,0,0,0,0,(-502258),0,0,0,0,0,0,0,0,(-512000),0,0,0,0,0,0,0,0,(-508377),0,0,0,0,0,0,0,0,(-504665),0,(-499032),0,0,0,0,0,0,(-499836),0,0,(-505312),5682,(-505307),(-512000),(-508985),(-502067),(-499652)],#[0,0,0,(-6698),23694,(-6687),(-6699),0,0,0,(-3015),0,0,0,0,0,(-6699),0,(-3401),0,0,0,0,0,0,0,(-1088),(-3052),0,0,0,0,0,0,0,(-1840),(-2798),0,0,0,0,0,0,0,0,1000,0,0,0,0,0,0,0,(-1844),(-1560),0,0,0,0,0,0,0,2092,0,(-4666),0,0,0,0,0,0,0,0,0,0,(-1100),20848,(-14899),(-8525),0,0],#[0,0,0,(-12479),(-12480),(-12481),(-12481),(-12484),0,(-12474),(-12478),0,0,0,0,0,0,0,(-12477),0,0,0,0,0,0,0,0,(-12478),0,0,0,0,0,0,0,0,(-12478),0,0,0,0,0,0,0,0,(-12481),0,0,0,0,0,0,0,0,(-12478),0,0,0,0,0,0,0,0,(-12477),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6829)]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,14510,(-1674),0,(-1648),13490,0,0,0,14694,0,0,0,0,0,13343,0,0,(-1726),0,0,0,0,0,(-1522),(-72815),0,0,0,0,0,0,0,0,(-52467),0,(-1907),0,0,0,0,0,(-1741),0,0,14276,0,0,0,0,0,13180,0,0,0,14264,(-1628),0,(-1559),13259,0,0,0,0,0,0,(-47923),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-1101166),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-500443),0,0,0,0,0,0,0,0,(-1059672),0,0,0,0,0,0,0,0,(-502912),0,0,0,0,0,0,0,0,(-495193),0,0,0,0,0,0,0,0,(-487385),0,(-1208100),0,0,0,0,0,0,(-475097),0,0,(-492742),(-550256),(-1094130),(-491297),(-487201),(-476758),(-470817)],#[0,0,4607,686,4782,6052,3762,0,0,0,4607,0,0,0,0,0,3762,0,4791,0,0,0,0,0,0,0,12138,12599,0,0,0,0,0,0,0,18845,9473,0,0,0,0,0,0,0,0,12704,0,0,0,0,0,0,0,14894,9578,0,0,0,0,0,0,0,18264,0,9431,0,0,0,0,0,0,0,0,0,0,20951,16603,12507,16603,0,0],#[0,0,(-6374),(-15327),(-521467),(-10722),(-167118),(-6119),0,(-13041),(-17141),0,0,0,0,0,0,0,(-13611),0,0,0,0,0,0,0,0,(-16992),0,0,0,0,0,0,0,0,(-509824),0,0,0,0,0,0,0,0,(-9188),0,0,0,0,0,0,0,0,(-148373),0,0,0,0,0,0,0,0,2371,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22006]]
def slot(i:Cell):ℕ := #[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4][i.val]?.getD 4
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [14,29,44,74]
def pinnedDonors : List Cell := [59]
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,(-8877),(-8877),0,0,0,0,0,(-8878),0,0,0,(-8890),0,0,0,(-8880),0,0,0,0,0,(-9132),0,0,0,0,0,0,0,0,0,(-8878),(-8876),0,0,0,0,0,0,0,(-9090),(-13178),0,0,0,0,0,0,0,(-9083),0,(-8879),0,0,0,0,0,(-8876),0,0,0,(-8880),0,0,0,(-8877),0,0,0,0,0,(-9892),(-8879),(-8879),0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,69,0,0,0,0,0,0,0,0,(-4059),0,0,0,0,0,0,0,0,5471,0,0,0,0,0,0,0,0,1855,0,0,0,0,0,0,0,0,(-1651),0,(-7287),0,0,0,0,0,0,(-6480),0,0,(-1005),(-512000),(-1014),5679,2668,(-4250),(-1013)],#[0,0,0,49771,(-9650),45799,2371,0,0,0,0,0,0,0,0,0,52064,0,0,0,0,0,0,0,0,0,(-2),(-8275),0,0,0,0,0,0,0,49596,(-2),0,0,0,0,0,0,0,(-6610),55836,0,0,0,0,0,0,0,(-2303),(-2),0,0,0,0,0,0,0,1,0,52541,0,0,0,0,0,0,0,0,0,(-5258),47447,(-4),48158,6187,0,0],#[0,0,0,0,0,0,0,0,0,0,32835,0,0,0,0,0,15361,0,(-5466),0,0,0,0,0,0,0,(-5468),47611,0,0,0,0,0,0,0,(-5115),(-1821),0,0,0,0,0,0,0,(-9258),(-31577),0,0,0,0,0,0,0,44187,(-8340),0,0,0,0,0,0,0,(-5467),0,(-72),0,0,0,0,0,0,0,0,0,(-3650),46995,4075,(-17643),(-5803),0,0]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,(-16584),(-24776),(-26957),0,0,0,0,0,(-29091),0,0,0,(-30247),0,0,0,(-28881),0,0,0,0,0,(-30436),0,0,0,0,0,0,0,0,0,(-26524),(-11973),0,0,0,0,0,0,0,(-28712),(-24985),0,0,0,0,0,0,0,(-37415),0,(-29331),0,0,0,0,0,(-30631),0,0,0,(-29385),0,0,0,(-30526),0,0,0,0,0,(-25762),(-24064),(-26245),0,0,0],#[0,0,0,0,0,0,0,0,0,0,8876,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-417798),0,0,0,0,0,0,0,0,(-6220),0,0,0,0,0,0,0,0,(-608769),0,0,0,0,0,0,0,0,(-451705),0,0,0,0,0,0,0,0,(-174726),0,(-3883),0,0,0,0,0,0,(-10131),0,0,(-437145),(-518993),(-16199),(-446903),(-184709),(-7726),(-6670)],#[0,0,(-2872),(-4750),(-117296),(-8262),(-10443),0,0,0,0,0,0,0,0,0,(-9906),0,(-2375),0,0,0,0,0,0,0,(-8748),(-63364),0,0,0,0,0,0,0,(-11864),(-105829),0,0,0,0,0,0,0,(-118808),(-7569),0,0,0,0,0,0,0,(-72079),(-5474),0,0,0,0,0,0,0,(-11842),0,(-10408),0,0,0,0,0,0,0,0,0,(-15976),(-14920),(-115496),(-13749),(-14473),0,0],#[0,0,(-2872),0,0,0,0,0,0,0,(-10576),0,0,0,0,0,(-37505),0,(-14748),0,0,0,0,0,0,0,(-21121),(-13531),0,0,0,0,0,0,0,(-72628),(-131161),0,0,0,0,0,0,0,(-144969),(-94895),0,0,0,0,0,0,0,(-25502),(-13812),0,0,0,0,0,0,0,(-17310),0,(-15917),0,0,0,0,0,0,0,0,0,(-15976),(-16633),(-21278),(-75714),(-25145),0,0]]
def slot(i:Cell):ℕ := #[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4][i.val]?.getD 4
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [22,45,68]
def pinnedDonors : List Cell := []
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-58728),(-49248),(-54693),(-49247),(-58766),0,0,0,0,(-49248),0,0,0,(-49247),0,0,0,(-49248),(-54931),0,0,0,(-54094),(-49251),(-49461),0,0,(-49248),0,0,0,(-49247),0,0,0,0,(-58924),(-49249),(-54726),(-49280),(-58963),0,0,0,0,0,0,(-49248),0,0,0,0,0,0,0,0,(-49250),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-298),(-621),0,0,0,0,0,(-299),0,0,0,(-298),0,0,0,(-336),0,0,0,0,0,(-299),0,0,(-548),0,0,0,0,0,(-301),(-511),0,(-300),0,0,0,0,0,(-301),0,0,0,(-300),0,0,0,(-300),0,0,0,0,0,(-302),(-951),(-300),0,0,0,0,0,0,0,(-301),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-411),(-453),0,0,0,0,(-1182),(-412),0,0,0,(-411),(-2699),0,0,(-449),0,0,0,0,0,(-411),0,0,(-661),0,0,0,0,0,(-413),(-623),0,(-413),0,0,0,0,0,(-413),0,0,(-1405),(-412),0,0,0,(-412),(-2667),0,0,0,0,(-414),(-1344),(-412),0,0,0,0,0,0,0,(-412),0,0,0,0]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-36824),0,0,0,0,0,0,(-59348),(-46579),(-61233),(-46997),(-60223),0,0,0,0,(-46362),0,0,0,(-47198),0,0,0,(-86072),(-61233),0,0,0,(-61233),(-86912),(-611071),0,0,(-46346),0,0,0,(-47182),0,0,0,0,(-59511),(-46547),(-61233),(-46997),(-60387),0,0,0,0,0,0,(-86909),0,0,0,0,0,0,0,0,(-605659),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,11970,13535,10998,0,0,0,0,0,(-701),0,0,0,(-1576),0,0,0,11772,0,0,0,0,0,10722,0,0,13535,0,0,0,0,0,12695,(-224744),0,11607,0,0,0,0,0,10519,0,0,0,(-864),0,0,0,(-1740),0,0,0,0,0,11484,12698,11135,0,0,0,0,0,0,0,(-219332),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,11842,(-795),10970,0,0,0,0,(-20868),(-29307),0,0,0,(-30318),(-23677),0,0,11864,0,0,0,0,0,10610,0,0,(-717),0,0,0,0,0,(-1761),(-138882),0,11683,0,0,0,0,0,10391,0,0,(-21286),(-29502),0,0,0,(-30514),(-23840),0,0,0,0,11476,(-1680),11059,0,0,0,0,0,0,0,(-133366),0,0,0,0]]
def slot(i:Cell):ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3][i.val]?.getD 3
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [24,49,74]
def pinnedDonors : List Cell := []
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,(-23686),(-22752),(-23728),(-23407),0,0,0,(-22753),(-27090),0,0,0,(-26122),(-24273),0,0,(-22789),0,0,0,0,0,(-22754),0,0,(-23001),0,0,0,0,0,(-22756),(-22966),0,(-22753),0,0,0,0,0,(-22756),0,0,(-22753),(-26867),0,0,0,(-25900),(-24018),0,0,0,(-22755),(-22755),(-22752),(-22754),(-22753),0,0,0,0,0,0,(-22754),0,0,0,0],#[0,0,0,(-5858),(-36250),(-5869),(-5858),0,0,0,(-9541),0,0,0,0,0,(-5858),0,(-9154),0,0,0,0,0,0,0,(-19747),(-9504),0,0,0,0,0,0,0,(-10719),(-9757),0,0,0,0,0,0,0,0,(-13558),0,0,0,0,0,0,0,(-21291),(-10997),0,0,0,0,0,0,0,(-22924),0,(-7891),0,0,0,0,0,0,0,0,0,0,(-12473),(-33407),2340,(-5048),0,0],#[0,0,0,0,0,0,0,0,0,0,(-50772),0,0,0,0,0,(-33299),0,(-15328),0,0,0,0,0,0,0,(-12473),(-76679),0,0,0,0,0,0,0,(-12823),(-16117),0,0,0,0,0,0,0,(-12433),12877,0,0,0,0,0,0,0,(-62331),(-12456),0,0,0,0,0,0,0,(-12470),0,(-17865),0,0,0,0,0,0,0,0,0,(-16114),(-64931),(-22014),(-296),(-12134),0,0]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-29936),(-32650),(-48728),(-32624),(-54350),0,0,0,(-53146),(-81822),0,0,0,(-81861),(-54497),0,0,(-32702),0,0,0,0,0,(-32498),0,0,(-49379),0,0,0,0,0,(-48965),(-157171),0,(-32883),0,0,0,0,0,(-32717),0,0,(-53564),(-82017),0,0,0,(-82057),(-54660),0,0,0,(-53576),(-32604),(-49613),(-32535),(-54581),0,0,0,0,0,0,(-152627),0,0,0,0],#[0,0,(-6036),(-26237),(-68527),(-33032),(-38067),0,0,0,(-43385),0,0,0,0,0,(-46385),0,(-17663),0,0,0,0,0,0,0,(-34871),(-37436),0,0,0,0,0,0,0,(-45266),(-60519),0,0,0,0,0,0,0,0,(-37842),0,0,0,0,0,0,0,(-52190),(-26061),0,0,0,0,0,0,0,(-44603),0,(-51187),0,0,0,0,0,0,0,0,0,0,(-46740),(-79572),(-38711),(-51145),0,0],#[0,0,(-6784),0,0,0,0,0,0,0,(-86840),0,0,0,0,0,(-63960),0,(-11680),0,0,0,0,0,0,0,(-15440),(-92454),0,0,0,0,0,0,0,(-35213),(-23569),0,0,0,0,0,0,0,(-26500),(-11407),0,0,0,0,0,0,0,(-93230),(-16260),0,0,0,0,0,0,0,(-22889),0,(-84525),0,0,0,0,0,0,0,0,0,(-27287),(-90446),(-145543),(-31848),(-23206),0,0]]
def slot(i:Cell):ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3][i.val]?.getD 3
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def globalFees(d:ℕ)(i s:Cell):ℤ :=
 (if d=10 then D10.extra i s else 0)+(if d=15 then D15.extra i s else 0)+
 (if d=23 then D23.extra i s else 0)+(if d=25 then D25.extra i s else 0)
def fourCharges(i s:Cell):ℤ := D10.extra i s+D15.extra i s+D23.extra i s+D25.extra i s
theorem trueFeesSum(i s:Cell): (∑d∈Icc 1 40,globalFees d i s)=fourCharges i s := by
 simp [globalFees,fourCharges,Finset.sum_add_distrib,Finset.mem_Icc]
def globalDividend(d:ℕ):ℤ := if d=10 then 518830 else if d=15 then 15361 else if d=23 then 59442 else if d=25 then 44730 else 0
def rowValues : Array ℤ := #[0,163840,223843,386391,274557,756963,284797,756664,633038,920682,305359,2128128,321959,931680,1257239,1579589,275362,1922086,320630,5326848,1295908,1038778,331570,3161209,828778,1157056,1396936,1986192,206189,4077833,223784,1830537,1249243,875857,1498459,9395200,322049,1045990,1426223,9241600,0,3113629,0,1680694,2233951,600603,0,9446400,284797,1918768,735551,1815793,0,3105309,907995,2817257,807215,729263,0,14712832,0,725167,2237181,1830537,935604,3348631,0,1572907,743981,3835423,0,14123008,0,796472,2383036,1778006,934619,3749859,0,13139968,1396936]
def seatValues : Array ℤ := #[0,0,3767792,2928624,2683378,2930470,3788948,5435732,0,5436028,3225072,1953119,1302887,1109255,1303279,1954974,3230171,0,3766245,1952717,932002,467650,331776,468068,932877,1955323,3777777,2927258,1302505,467433,165888,82944,165888,468269,1303555,2930514,2669812,1109255,331776,82944,0,82944,331776,1110094,2687949,2927542,1302670,467417,165888,82944,165888,468253,1303758,2941372,3769824,1953103,932165,467618,331776,468068,933041,1955455,3781354,5426411,3228003,1953316,1302793,1110091,1303142,1955159,0,5435793,0,0,3783333,2928798,2682537,2929629,3789122,5434034,7965938]
def ro(i:Cell):ℤ:=rowValues[i.val]?.getD 0
def co(s:Cell):ℤ:=seatValues[s.val]?.getD 0
theorem jointPhysicalTotal : (∑i,ro i)+(∑s,co s)-(∑d∈Icc 1 40,chart.low d)-(∑d∈Icc 1 40,globalDividend d)=306037184:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace OriginalGridIntegerCover

structure Mark where
  x : ℤ
  y : ℤ
  fee : ℤ
  deriving DecidableEq, Repr
structure Box where
  lx : ℤ
  ux : ℤ
  ly : ℤ
  uy : ℤ
  fee : ℤ
  deriving DecidableEq, Repr
def enclosed (b : Box) (p : Mark) : Prop :=
 b.lx ≤ p.x ∧ p.x ≤ b.ux ∧ b.ly ≤ p.y ∧ p.y ≤ b.uy ∧ p.fee ≤ b.fee
instance (b : Box) (p : Mark) : Decidable (enclosed b p) := by unfold enclosed; infer_instance

inductive Cover where
 | leaf (box : Box)
 | fork (box : Box) (count : ℕ) (l r : Cover)
def roof : Cover → Box
 | .leaf b => b
 | .fork b _ _ _ => b
def member : Cover → Mark → Bool
 | .leaf b,p => decide (enclosed b p)
 | .fork b _ l r,p => decide (enclosed b p) && (member l p || member r p)
private theorem andParts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
 cases a <;> cases b <;> simp_all
private theorem orParts {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
 cases a <;> cases b <;> simp_all
theorem insideRoof (c : Cover) (p : Mark) (h : member c p = true) : enclosed (roof c) p := by
 cases c with
 | leaf b => exact of_decide_eq_true h
 | fork b n l r => exact of_decide_eq_true (andParts h).1
theorem descendant {b : Box} {n : ℕ} {l r : Cover} {p : Mark}
 (h : member (.fork b n l r) p = true) : member l p = true ∨ member r p = true :=
 orParts (andParts h).2
def separation (lo hi : ℤ) := max 0 (max lo (-hi))
theorem componentSquare (lo hi v : ℤ) (hl : lo ≤ v) (hr : v ≤ hi) :
 (separation lo hi)^2 ≤ v^2 := by
 unfold separation
 by_cases hp : 0 ≤ lo
 · rw [max_eq_left (show -hi ≤ lo by omega), max_eq_right hp]
   nlinarith only [mul_nonneg (show 0 ≤ v-lo by omega) (show 0 ≤ v+lo by omega)]
 by_cases hn : hi ≤ 0
 · rw [max_eq_right (show lo ≤ -hi by omega), max_eq_right (show 0 ≤ -hi by omega)]
   nlinarith only [mul_nonneg (show 0 ≤ hi-v by omega) (show 0 ≤ -hi-v by omega)]
 rw [max_eq_left (max_le (by omega) (by omega))]
 exact_mod_cast sq_nonneg v

def pays (k t : ℤ) (a b : Box) : Prop :=
 t+a.fee+b.fee ≤ k*((separation (a.lx+b.lx) (a.ux+b.ux))^2+(separation (a.ly+b.ly) (a.uy+b.uy))^2)
instance (k t : ℤ) (a b : Box) : Decidable (pays k t a b) := by unfold pays; infer_instance
def priced (k t : ℤ) (p q : Mark) : Prop :=
 t+p.fee+q.fee ≤ k*((p.x+q.x)^2+(p.y+q.y)^2)
theorem rectangleSound {k t : ℤ} (hk : 0≤k) {a b : Box} {p q : Mark}
 (h : pays k t a b) (hp : enclosed a p) (hq : enclosed b q) : priced k t p q := by
 rcases hp with ⟨px,Xp,py,Yp,pf⟩
 rcases hq with ⟨qx,Xq,qy,Yq,qf⟩
 have hx:=componentSquare _ _ _ (add_le_add px qx) (add_le_add Xp Xq)
 have hy:=componentSquare _ _ _ (add_le_add py qy) (add_le_add Yp Yq)
 have namedFees : t+p.fee+q.fee ≤ t+a.fee+b.fee := by omega
 exact namedFees.trans (h.trans (mul_le_mul_of_nonneg_left (add_le_add hx hy) hk))

def certified : ℕ → ℤ → ℤ → Cover → Cover → Bool
 | 0,_,_,_,_ => false
 | f+1,k,t,a,b => if pays k t (roof a) (roof b) then true else
    match a,b with
    | .leaf _,.leaf _ => false
    | .fork _ _ l r,.leaf y => certified f k t l (.leaf y) && certified f k t r (.leaf y)
    | .leaf x,.fork _ _ l r => certified f k t (.leaf x) l && certified f k t (.leaf x) r
    | .fork x m l r,.fork y n u v =>
       if m>n then certified f k t l (.fork y n u v) && certified f k t r (.fork y n u v)
       else certified f k t (.fork x m l r) u && certified f k t (.fork x m l r) v

theorem certificateSound (f : ℕ) (k t : ℤ) (hk : 0≤k) (a b : Cover) (p q : Mark)
 (ha : member a p=true) (hb : member b q=true) (h : certified f k t a b=true) :
 priced k t p q := by
 induction f generalizing a b with
 | zero => simp [certified] at h
 | succ f ih =>
   by_cases pay : pays k t (roof a) (roof b)
   · exact rectangleSound hk pay (insideRoof a p ha) (insideRoof b q hb)
   simp only [certified,if_neg pay] at h
   cases a with
   | leaf x =>
     cases b with
     | leaf y => contradiction
     | fork y n u v =>
       rcases descendant hb with hu|hv
       · exact ih _ _ ha hu (andParts h).1
       · exact ih _ _ ha hv (andParts h).2
   | fork x m l r =>
     cases b with
     | leaf y =>
       rcases descendant ha with hl|hr
       · exact ih _ _ hl hb (andParts h).1
       · exact ih _ _ hr hb (andParts h).2
     | fork y n u v =>
       dsimp only at h
       by_cases hmn : m>n
       · rw [if_pos hmn] at h
         rcases descendant ha with hl|hr
         · exact ih _ _ hl hb (andParts h).1
         · exact ih _ _ hr hb (andParts h).2
       · rw [if_neg hmn] at h
         rcases descendant hb with hu|hv
         · exact ih _ _ ha hu (andParts h).1
         · exact ih _ _ ha hv (andParts h).2
end OriginalGridIntegerCover
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
open OriginalGridIntegerCover
def leftTreerllllr : Cover := .fork ⟨(-5),(-2),(-7),(-7),6330⟩ 3 (.leaf ⟨(-5),(-5),(-7),(-7),6225⟩) (.fork ⟨(-3),(-2),(-7),(-7),6330⟩ 2 (.leaf ⟨(-2),(-2),(-7),(-7),3204⟩) (.leaf ⟨(-3),(-3),(-7),(-7),6330⟩))
def leftTreerlllrr : Cover := .fork ⟨(-1),(-1),(-7),(-5),7153⟩ 3 (.leaf ⟨(-1),(-1),(-6),(-6),3057⟩) (.fork ⟨(-1),(-1),(-7),(-5),7153⟩ 2 (.leaf ⟨(-1),(-1),(-7),(-7),6978⟩) (.leaf ⟨(-1),(-1),(-5),(-5),7153⟩))
def leftTreerllrlr : Cover := .fork ⟨(-4),(-1),(-3),(-1),6133⟩ 3 (.leaf ⟨(-4),(-4),(-1),(-1),5804⟩) (.fork ⟨(-2),(-1),(-3),(-2),6133⟩ 2 (.leaf ⟨(-2),(-2),(-2),(-2),3459⟩) (.leaf ⟨(-1),(-1),(-3),(-3),6133⟩))
def leftTreerllrrl : Cover := .fork ⟨(-5),(-1),(-4),(-2),8423⟩ 3 (.leaf ⟨(-5),(-5),(-2),(-2),6480⟩) (.fork ⟨(-3),(-1),(-4),(-2),8423⟩ 2 (.leaf ⟨(-3),(-3),(-2),(-2),6585⟩) (.leaf ⟨(-1),(-1),(-4),(-4),8423⟩))
def leftTreerllrrr : Cover := .fork ⟨0,0,(-4),(-2),14577⟩ 3 (.leaf ⟨0,0,(-2),(-2),6133⟩) (.fork ⟨0,0,(-4),(-3),14577⟩ 2 (.leaf ⟨0,0,(-3),(-3),10229⟩) (.leaf ⟨0,0,(-4),(-4),14577⟩))
def leftTreerll : Cover := .fork ⟨(-5),0,(-9),(-1),14577⟩ 21 (.fork ⟨(-5),0,(-9),(-4),7153⟩ 10 (.fork ⟨(-5),(-2),(-7),(-4),6330⟩ 5 (.leaf ⟨(-5),(-4),(-7),(-4),3099⟩) leftTreerllllr) (.fork ⟨(-1),0,(-9),(-5),7153⟩ 5 (.leaf ⟨0,0,(-9),(-8),6978⟩) leftTreerlllrr)) (.fork ⟨(-5),0,(-4),(-1),14577⟩ 11 (.fork ⟨(-4),(-1),(-4),(-1),6133⟩ 5 (.leaf ⟨(-4),(-3),(-4),(-2),3354⟩) leftTreerllrlr) (.fork ⟨(-5),0,(-4),(-2),14577⟩ 6 leftTreerllrrl leftTreerllrrr))
def leftTreerlrllr : Cover := .fork ⟨(-6),(-3),1,1,12471⟩ 3 (.leaf ⟨(-6),(-6),1,1,5764⟩) (.leaf ⟨(-5),(-3),1,1,12471⟩)
def leftTreerlrrlr : Cover := .fork ⟨(-1),0,(-1),0,10229⟩ 3 (.leaf ⟨(-1),(-1),(-1),(-1),5223⟩) (.leaf ⟨0,0,(-1),0,10229⟩)
def leftTreerlrrrl : Cover := .fork ⟨(-3),(-2),1,4,11890⟩ 3 (.leaf ⟨(-2),(-2),2,2,2937⟩) (.leaf ⟨(-3),(-2),1,4,11890⟩)
def leftTreerlr : Cover := .fork ⟨(-8),0,(-1),6,12726⟩ 22 (.fork ⟨(-8),(-3),(-1),6,12726⟩ 11 (.fork ⟨(-6),(-3),(-1),1,12471⟩ 5 (.leaf ⟨(-4),(-3),(-1),0,5234⟩) leftTreerlrllr) (.leaf ⟨(-8),(-5),2,6,12726⟩)) (.fork ⟨(-3),0,(-1),6,12145⟩ 11 (.fork ⟨(-2),0,(-1),0,10229⟩ 5 (.leaf ⟨(-2),(-1),(-1),0,1853⟩) leftTreerlrrlr) (.fork ⟨(-3),(-2),1,6,12145⟩ 6 leftTreerlrrrl (.leaf ⟨(-3),(-2),4,6,12145⟩)))
def leftTreerrlrll : Cover := .fork ⟨1,3,(-9),(-6),11844⟩ 2 (.leaf ⟨3,3,(-9),(-9),11844⟩) (.leaf ⟨1,1,(-6),(-6),7910⟩)
def leftTreerrl : Cover := .fork ⟨1,7,(-9),(-3),23322⟩ 22 (.fork ⟨1,5,(-9),(-3),7415⟩ 11 (.fork ⟨1,4,(-9),(-5),7340⟩ 5 (.leaf ⟨1,4,(-8),(-5),3810⟩) (.leaf ⟨1,3,(-9),(-6),7340⟩)) (.fork ⟨1,5,(-5),(-3),7415⟩ 6 (.leaf ⟨1,2,(-5),(-3),3562⟩) (.leaf ⟨5,5,(-5),(-3),7415⟩))) (.fork ⟨1,7,(-9),(-3),23322⟩ 11 (.fork ⟨1,6,(-9),(-6),11949⟩ 5 leftTreerrlrll (.leaf ⟨5,6,(-9),(-6),11949⟩)) (.fork ⟨2,7,(-9),(-3),23322⟩ 6 (.leaf ⟨2,7,(-9),(-6),23322⟩) (.leaf ⟨7,7,(-5),(-3),18974⟩)))
def leftTreerrrlll : Cover := .fork ⟨0,1,(-1),1,26613⟩ 2 (.leaf ⟨1,1,(-1),(-1),14509⟩) (.leaf ⟨0,0,1,1,26613⟩)
def leftTreerrrllr : Cover := .fork ⟨0,1,2,6,25768⟩ 3 (.leaf ⟨0,0,2,2,22692⟩) (.leaf ⟨0,1,5,6,25768⟩)
def leftTreerrrlrl : Cover := .fork ⟨0,1,0,4,28058⟩ 3 (.leaf ⟨1,1,0,0,26613⟩) (.leaf ⟨0,0,3,4,28058⟩)
def leftTreerrrlrr : Cover := .fork ⟨2,7,(-1),0,31479⟩ 3 (.leaf ⟨2,2,(-1),(-1),26797⟩) (.leaf ⟨4,7,(-1),0,31479⟩)
def leftTreerrrrll : Cover := .fork ⟨3,6,(-1),(-1),34605⟩ 2 (.leaf ⟨3,3,(-1),(-1),34605⟩) (.leaf ⟨6,6,(-1),(-1),31584⟩)
def leftTreerrrrlr : Cover := .fork ⟨5,8,(-1),3,42957⟩ 3 (.leaf ⟨5,5,(-1),(-1),34710⟩) (.leaf ⟨8,8,2,3,42957⟩)
def leftTreerrr : Cover := .fork ⟨0,8,(-1),7,42957⟩ 22 (.fork ⟨0,7,(-1),6,31479⟩ 11 (.fork ⟨0,1,(-1),6,26613⟩ 5 leftTreerrrlll leftTreerrrllr) (.fork ⟨0,7,(-1),4,31479⟩ 6 leftTreerrrlrl leftTreerrrlrr)) (.fork ⟨2,8,(-1),7,42957⟩ 11 (.fork ⟨3,8,(-1),3,42957⟩ 5 leftTreerrrrll leftTreerrrrlr) (.fork ⟨2,8,4,7,40851⟩ 6 (.leaf ⟨2,5,7,7,40851⟩) (.leaf ⟨6,8,4,7,40270⟩)))
def leftTree : Cover := .fork ⟨(-8),8,(-9),7,42957⟩ 174 (.leaf ⟨(-8),6,(-9),5,(-322)⟩) (.fork ⟨(-8),8,(-9),7,42957⟩ 87 (.fork ⟨(-8),0,(-9),6,14577⟩ 43 leftTreerll leftTreerlr) (.fork ⟨0,8,(-9),7,42957⟩ 44 leftTreerrl leftTreerrr))
def rightTreelrr : Cover := .fork ⟨(-5),7,(-5),7,(-489059)⟩ 19 (.fork ⟨(-5),1,(-3),7,(-489059)⟩ 9 (.fork ⟨(-5),1,(-3),3,(-489059)⟩ 4 (.leaf ⟨(-5),(-2),3,3,(-496867)⟩) (.leaf ⟨(-1),1,(-3),3,(-489059)⟩)) (.leaf ⟨(-5),(-2),5,7,(-489422)⟩)) (.leaf ⟨3,7,(-5),5,(-489108)⟩)
def rightTreerlllll : Cover := .fork ⟨(-5),(-4),1,2,(-485749)⟩ 2 (.leaf ⟨(-5),(-5),2,2,(-485933)⟩) (.leaf ⟨(-4),(-4),1,1,(-485749)⟩)
def rightTreerllllr : Cover := .fork ⟨(-3),(-2),1,2,(-488218)⟩ 2 (.leaf ⟨(-3),(-3),2,2,(-488402)⟩) (.leaf ⟨(-2),(-2),1,1,(-488218)⟩)
def rightTreerlllrl : Cover := .fork ⟨1,2,(-5),(-4),(-478048)⟩ 2 (.leaf ⟨1,1,(-4),(-4),(-478232)⟩) (.leaf ⟨2,2,(-5),(-5),(-478048)⟩)
def rightTreerlllrr : Cover := .fork ⟨(-2),1,(-1),2,(-476787)⟩ 3 (.leaf ⟨(-2),(-2),2,2,(-480683)⟩) (.fork ⟨(-1),1,(-1),1,(-476787)⟩ 2 (.leaf ⟨(-1),(-1),1,1,(-480499)⟩) (.leaf ⟨1,1,(-1),(-1),(-476787)⟩))
def rightTreerllrlr : Cover := .fork ⟨(-1),1,0,2,(-472691)⟩ 3 (.leaf ⟨(-1),(-1),2,2,(-472875)⟩) (.fork ⟨0,1,0,1,(-472691)⟩ 2 (.leaf ⟨0,0,1,1,(-472691)⟩) (.leaf ⟨1,1,0,0,(-472691)⟩))
def rightTreerllrrl : Cover := .fork ⟨0,2,0,2,(-460587)⟩ 2 (.leaf ⟨0,0,2,2,(-460587)⟩) (.leaf ⟨2,2,0,0,(-462064)⟩)
def rightTreerllrrr : Cover := .fork ⟨1,2,1,2,(-456123)⟩ 3 (.leaf ⟨1,1,1,1,(-460403)⟩) (.fork ⟨1,2,1,2,(-456123)⟩ 2 (.leaf ⟨1,1,2,2,(-456307)⟩) (.leaf ⟨2,2,1,1,(-456123)⟩))
def rightTreerll : Cover := .fork ⟨(-5),2,(-5),2,(-456123)⟩ 19 (.fork ⟨(-5),2,(-5),2,(-476787)⟩ 9 (.fork ⟨(-5),(-2),1,2,(-485749)⟩ 4 rightTreerlllll rightTreerllllr) (.fork ⟨(-2),2,(-5),2,(-476787)⟩ 5 rightTreerlllrl rightTreerlllrr)) (.fork ⟨(-1),2,(-2),2,(-456123)⟩ 10 (.fork ⟨(-1),2,(-2),2,(-472507)⟩ 5 (.leaf ⟨2,2,(-2),(-1),(-472507)⟩) rightTreerllrlr) (.fork ⟨0,2,0,2,(-456123)⟩ 5 rightTreerllrrl rightTreerllrrr))
def rightTreerlrrlr : Cover := .fork ⟨1,2,3,6,(-463415)⟩ 3 (.leaf ⟨1,1,4,4,(-473711)⟩) (.fork ⟨1,2,3,6,(-463415)⟩ 2 (.leaf ⟨1,1,3,3,(-472491)⟩) (.leaf ⟨2,2,6,6,(-463415)⟩))
def rightTreerlrrrr : Cover := .fork ⟨0,2,6,7,(-457327)⟩ 3 (.leaf ⟨0,0,6,6,(-461607)⟩) (.fork ⟨1,2,6,7,(-457327)⟩ 2 (.leaf ⟨1,1,6,6,(-457327)⟩) (.leaf ⟨2,2,7,7,(-457474)⟩))
def rightTreerlr : Cover := .fork ⟨(-5),2,3,7,(-457327)⟩ 19 (.fork ⟨(-5),2,3,7,(-474042)⟩ 9 (.leaf ⟨(-5),(-1),5,7,(-481703)⟩) (.leaf ⟨(-1),2,3,7,(-474042)⟩)) (.fork ⟨(-1),2,3,7,(-457327)⟩ 10 (.fork ⟨(-1),2,3,6,(-463415)⟩ 5 (.leaf ⟨(-1),2,5,6,(-473858)⟩) rightTreerlrrlr) (.fork ⟨0,2,5,7,(-457327)⟩ 5 (.leaf ⟨1,1,5,7,(-461754)⟩) rightTreerlrrrr))
def rightTreerrlrrr : Cover := .fork ⟨5,6,1,2,(-456541)⟩ 3 (.leaf ⟨6,6,2,2,(-460833)⟩) (.fork ⟨5,6,1,1,(-456541)⟩ 2 (.leaf ⟨5,5,1,1,(-460821)⟩) (.leaf ⟨6,6,1,1,(-456541)⟩))
def rightTreerrl : Cover := .fork ⟨3,7,(-5),2,(-456541)⟩ 19 (.leaf ⟨3,7,(-5),2,(-477021)⟩) (.fork ⟨3,7,(-1),2,(-456541)⟩ 10 (.leaf ⟨3,7,(-1),2,(-472543)⟩) (.fork ⟨5,7,0,2,(-456541)⟩ 5 (.leaf ⟨6,7,0,1,(-462482)⟩) rightTreerrlrrr))
def rightTreerrrrrl : Cover := .fork ⟨6,7,2,6,(-456553)⟩ 2 (.leaf ⟨7,7,2,2,(-456553)⟩) (.leaf ⟨6,6,6,6,(-461838)⟩)
def rightTreerrrrrr : Cover := .fork ⟨5,7,6,7,(-457558)⟩ 3 (.leaf ⟨5,5,7,7,(-461917)⟩) (.leaf ⟨6,7,6,7,(-457558)⟩)
def rightTreerrr : Cover := .fork ⟨3,7,2,7,(-456553)⟩ 19 (.leaf ⟨3,6,3,7,(-474126)⟩) (.fork ⟨3,7,2,7,(-456553)⟩ 10 (.leaf ⟨3,7,3,7,(-463499)⟩) (.fork ⟨5,7,2,7,(-456553)⟩ 5 rightTreerrrrrl rightTreerrrrrr))
def rightTree : Cover := .fork ⟨(-6),8,(-6),8,(-456123)⟩ 152 (.fork ⟨(-6),8,(-6),8,(-489059)⟩ 76 (.leaf ⟨(-6),8,(-6),8,(-551982)⟩) (.fork ⟨(-5),8,(-5),8,(-489059)⟩ 38 (.leaf ⟨(-3),8,(-4),8,(-502169)⟩) rightTreelrr)) (.fork ⟨(-5),7,(-5),7,(-456123)⟩ 76 (.fork ⟨(-5),2,(-5),7,(-456123)⟩ 38 rightTreerll rightTreerlr) (.fork ⟨3,7,(-5),7,(-456541)⟩ 38 rightTreerrl rightTreerrr))
theorem compactDualGeometry : certified 24 4096 454270 leftTree rightTree=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
def leftMark(s t:Cell): Mark := ⟨0+x0 s+x0 t,(-1)+y0 s+y0 t,fees 49 s+fees 69 t⟩
theorem leftDomain : (places 49).all (fun s=>(places 69).all (fun t=>member leftTree (leftMark s t)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
def rightMark(s t:Cell): Mark := ⟨0+x0 s+x0 t,0+y0 s+y0 t,fees 9 s+fees 29 t⟩
theorem rightDomain : (places 9).all (fun s=>(places 29).all (fun t=>member rightTree (rightMark s t)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
theorem sumOfListedOwners (L:List Cell)(good:L.Nodup)(f:Cell→ℤ):
 (∑i∈L.toFinset,f i)=(L.map f).sum:=by
 induction L with
 | nil=>simp
 | cons i xs ih=>
  have h:=List.nodup_cons.mp good
  simp [List.toFinset_cons,h.1,ih h.2]
theorem trueFixedAndFreeAxis(q:Board)(f:ReifiedOriginal.Frame)(held:f.holds q)
 (d:ℕ)(v:Cell→ℤ)(half:Cell→ℤ)(coord:∀s,v s=2*half s)
 (P L:List Cell)(physical:labels d=(P++L).toFinset)(distinct:(P++L).Nodup)
 (pinned:∀i∈P,i∈f.pinned)(off:ℤ)(numeric:(P.map (fun i=>half (f.pos i))).sum=off):
 (∑i∈labels d,v (q i))=2*(off+(L.map (fun i=>half (q i))).sum):=by
 have fix:(P.map (fun i=>half (q i)))=(P.map (fun i=>half (f.pos i))):=by
  apply List.map_congr_left
  intro i hi
  rw [held i (pinned i hi)]
 calc
  _ = (∑i∈labels d,2*half (q i)):=by apply Finset.sum_congr rfl; intro i _; exact coord _
  _ = 2*(∑i∈labels d,half (q i)):=by rw [Finset.mul_sum]
  _ = _:=by rw [physical,sumOfListedOwners (P++L) distinct, List.map_append,List.sum_append,fix,numeric]
theorem trueSparseWageList(q:Board)(L:List Cell)(nd:L.Nodup)(g w fee:Cell→Cell→ℤ)
 (inside:∀i∈L,g i (q i)-w i (q i)=fee i (q i))
 (outside:∀i∉L,g i (q i)-w i (q i)=0):
 (∑i,g i (q i))-(∑i,w i (q i))=(L.map (fun i=>fee i (q i))).sum:=by
 have trim:(∑i∈L.toFinset,(g i (q i)-w i (q i)))=∑i,(g i (q i)-w i (q i)):=by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  exact outside i (by simpa using h)
 rw [←Finset.sum_sub_distrib,←trim,←sumOfListedOwners L nd]
 apply Finset.sum_congr rfl
 intro i hi
 exact inside i (by simpa using hi)
theorem trueOriginalBankFromJointTwoAxis(d:ℕ)(sc lo bonus m ox oy:ℤ)(q:Board)
 (w:Wage)(g fee:Cell→Cell→ℤ)(L:List Cell)(a b:Cell→ℤ)
 (s1:(∑i∈labels d,x (q i))=2*(ox+(L.map (fun i=>a (q i))).sum))
 (s2:(∑i∈labels d,y (q i))=2*(oy+(L.map (fun i=>b (q i))).sum))
 (incomes:(∑i,g i (q i))-(∑i,w d i (q i))=(L.map (fun i=>fee i (q i))).sum)
 (scale:m=4*sc*(d.totient:ℤ))
 (safe:lo+bonus+(L.map (fun i=>fee i (q i))).sum ≤ m*((ox+(L.map (fun i=>a (q i))).sum)^2+(oy+(L.map (fun i=>b (q i))).sum)^2)):
 lo+bonus+(∑i,g i (q i)) ≤ bank sc w q d:=by
 unfold bank scatter
 rw [s1,s2]
 rw [←incomes,scale] at safe
 linarith only [safe]
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 454270+(donors.map (fun i=>fees i (q i))).sum ≤ 4096*((0+(donors.map (fun i=>x0 (q i))).sum)^2+((-1)+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have lefts:q 49∈places 49:=List.mem_toFinset.mp (held 49 (by decide))
 have leftt:q 69∈places 69:=List.mem_toFinset.mp (held 69 (by decide))
 have leftGood:member leftTree (leftMark (q 49) (q 69))=true:=(List.all_eq_true.mp (List.all_eq_true.mp leftDomain _ lefts) _ leftt)
 have rights:q 9∈places 9:=List.mem_toFinset.mp (held 9 (by decide))
 have rightt:q 29∈places 29:=List.mem_toFinset.mp (held 29 (by decide))
 have rightGood:member rightTree (rightMark (q 9) (q 29))=true:=(List.all_eq_true.mp (List.all_eq_true.mp rightDomain _ rights) _ rightt)
 have paid:=certificateSound 24 4096 454270 (by decide) leftTree rightTree _ _ leftGood rightGood compactDualGeometry
 simp only [priced,leftMark,rightMark] at paid
 simp only [donors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 nlinarith only [paid]

theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 10+518830+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 10:=by
 have shape:labels 10=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 10 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 10 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins (-1) (by decide +kernel)
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 10 i s=(if i∈donors then fees i s else 0):=by decide +kernel
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 10 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 10 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 10) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 10 chart.scale (chart.low 10) 518830 4096 0 (-1) q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 10+518830=454270:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D10
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
open OriginalGridIntegerCover
def leftTreelll : Cover := .fork ⟨(-12),(-7),(-11),(-5),(-14845)⟩ 25 (.leaf ⟨(-10),(-7),(-11),(-5),(-39524)⟩) (.fork ⟨(-12),(-7),(-11),(-5),(-14845)⟩ 13 (.fork ⟨(-10),(-7),(-11),(-9),(-14845)⟩ 6 (.leaf ⟨(-10),(-9),(-10),(-9),(-30115)⟩) (.leaf ⟨(-8),(-7),(-11),(-10),(-14845)⟩)) (.fork ⟨(-12),(-9),(-8),(-5),(-19456)⟩ 7 (.leaf ⟨(-12),(-12),(-7),(-5),(-19456)⟩) (.leaf ⟨(-11),(-9),(-8),(-6),(-27160)⟩)))
def leftTreellrrrl : Cover := .fork ⟨(-6),(-4),(-9),(-8),(-32257)⟩ 3 (.leaf ⟨(-6),(-6),(-8),(-8),(-38588)⟩) (.leaf ⟨(-5),(-4),(-9),(-8),(-32257)⟩)
def leftTreellrrrr : Cover := .fork ⟨(-5),(-4),(-7),(-5),(-26936)⟩ 4 (.leaf ⟨(-5),(-4),(-7),(-7),(-28634)⟩) (.leaf ⟨(-4),(-4),(-6),(-5),(-26936)⟩)
def leftTreellr : Cover := .fork ⟨(-7),(-4),(-12),(-5),(-25504)⟩ 25 (.leaf ⟨(-7),(-4),(-11),(-5),(-40769)⟩) (.fork ⟨(-6),(-4),(-12),(-5),(-25504)⟩ 13 (.fork ⟨(-6),(-4),(-12),(-9),(-25504)⟩ 6 (.leaf ⟨(-6),(-4),(-12),(-12),(-25504)⟩) (.leaf ⟨(-6),(-5),(-11),(-9),(-30396)⟩)) (.fork ⟨(-6),(-4),(-9),(-5),(-26936)⟩ 7 leftTreellrrrl leftTreellrrrr))
def leftTreelrlrlr : Cover := .fork ⟨(-9),(-8),(-4),(-2),(-29396)⟩ 3 (.leaf ⟨(-9),(-9),(-4),(-4),(-41012)⟩) (.fork ⟨(-9),(-8),(-3),(-2),(-29396)⟩ 2 (.leaf ⟨(-9),(-9),(-2),(-2),(-29396)⟩) (.leaf ⟨(-8),(-8),(-3),(-3),(-37100)⟩))
def leftTreelrlrrl : Cover := .fork ⟨(-8),(-7),(-3),(-2),(-31584)⟩ 3 (.leaf ⟨(-7),(-7),(-2),(-2),(-40287)⟩) (.fork ⟨(-8),(-7),(-3),(-2),(-31584)⟩ 2 (.leaf ⟨(-8),(-8),(-2),(-2),(-31584)⟩) (.leaf ⟨(-7),(-7),(-3),(-3),(-39288)⟩))
def leftTreelrlrrr : Cover := .fork ⟨(-6),(-5),(-4),(-1),(-33094)⟩ 4 (.leaf ⟨(-6),(-5),(-4),(-4),(-33094)⟩) (.fork ⟨(-6),(-6),(-3),(-1),(-33503)⟩ 2 (.leaf ⟨(-6),(-6),(-3),(-3),(-33503)⟩) (.leaf ⟨(-6),(-6),(-1),(-1),(-33894)⟩))
def leftTreelrl : Cover := .fork ⟨(-11),(-4),(-4),(-1),(-29396)⟩ 25 (.fork ⟨(-11),(-4),(-4),(-1),(-41272)⟩ 12 (.leaf ⟨(-11),(-7),(-4),(-1),(-41272)⟩) (.leaf ⟨(-6),(-4),(-4),(-2),(-41729)⟩)) (.fork ⟨(-11),(-5),(-4),(-1),(-29396)⟩ 13 (.fork ⟨(-11),(-8),(-4),(-1),(-29396)⟩ 6 (.leaf ⟨(-11),(-10),(-4),(-1),(-33119)⟩) leftTreelrlrlr) (.fork ⟨(-8),(-5),(-4),(-1),(-31584)⟩ 7 leftTreelrlrrl leftTreelrlrrr))
def leftTreelrrrrl : Cover := .fork ⟨(-6),(-4),(-1),1,(-42086)⟩ 3 (.leaf ⟨(-6),(-6),0,0,(-42086)⟩) (.leaf ⟨(-6),(-4),(-1),1,(-44267)⟩)
def leftTreelrr : Cover := .fork ⟨(-11),(-4),(-1),4,(-42086)⟩ 26 (.leaf ⟨(-11),(-4),0,4,(-55749)⟩) (.fork ⟨(-10),(-4),(-1),4,(-42086)⟩ 13 (.leaf ⟨(-10),(-7),0,3,(-45897)⟩) (.fork ⟨(-7),(-4),(-1),4,(-42086)⟩ 7 leftTreelrrrrl (.leaf ⟨(-7),(-4),2,4,(-47557)⟩)))
def leftTreerllrlr : Cover := .fork ⟨(-3),(-2),(-8),(-7),(-34640)⟩ 3 (.leaf ⟨(-3),(-3),(-8),(-8),(-36338)⟩) (.fork ⟨(-3),(-2),(-8),(-7),(-34640)⟩ 2 (.leaf ⟨(-3),(-3),(-7),(-7),(-34640)⟩) (.leaf ⟨(-2),(-2),(-8),(-8),(-38812)⟩))
def leftTreerllrrl : Cover := .fork ⟨(-1),0,(-10),(-8),(-27949)⟩ 3 (.leaf ⟨0,0,(-10),(-10),(-27949)⟩) (.leaf ⟨(-1),(-1),(-9),(-8),(-37595)⟩)
def leftTreerllrrr : Cover := .fork ⟨0,2,(-9),(-8),(-28606)⟩ 4 (.leaf ⟨0,0,(-9),(-8),(-28606)⟩) (.leaf ⟨2,2,(-9),(-8),(-37876)⟩)
def leftTreerll : Cover := .fork ⟨(-3),3,(-12),(-7),(-25785)⟩ 25 (.leaf ⟨(-3),3,(-12),(-8),(-40510)⟩) (.fork ⟨(-3),2,(-12),(-7),(-25785)⟩ 13 (.fork ⟨(-3),(-1),(-12),(-7),(-25785)⟩ 6 (.leaf ⟨(-2),(-1),(-12),(-11),(-25785)⟩) leftTreerllrlr) (.fork ⟨(-1),2,(-10),(-8),(-27949)⟩ 7 leftTreerllrrl leftTreerllrrr))
def leftTreerlrrll : Cover := .fork ⟨(-3),(-1),(-7),(-6),(-36821)⟩ 3 (.leaf ⟨(-3),(-3),(-6),(-6),(-36821)⟩) (.leaf ⟨(-2),(-1),(-7),(-7),(-39776)⟩)
def leftTreerlrrlr : Cover := .fork ⟨(-3),(-1),(-4),(-4),(-29283)⟩ 3 (.leaf ⟨(-3),(-3),(-4),(-4),(-37475)⟩) (.fork ⟨(-2),(-1),(-4),(-4),(-29283)⟩ 2 (.leaf ⟨(-1),(-1),(-4),(-4),(-42295)⟩) (.leaf ⟨(-2),(-2),(-4),(-4),(-29283)⟩))
def leftTreerlrrrl : Cover := .fork ⟨0,3,(-7),(-6),(-37118)⟩ 3 (.leaf ⟨0,0,(-6),(-6),(-37118)⟩) (.leaf ⟨2,3,(-7),(-7),(-39981)⟩)
def leftTreerlr : Cover := .fork ⟨(-3),4,(-7),(-4),(-29283)⟩ 25 (.leaf ⟨(-3),3,(-7),(-5),(-44057)⟩) (.fork ⟨(-3),4,(-7),(-4),(-29283)⟩ 13 (.fork ⟨(-3),(-1),(-7),(-4),(-29283)⟩ 6 leftTreerlrrll leftTreerlrrlr) (.fork ⟨0,4,(-7),(-5),(-37118)⟩ 7 leftTreerlrrrl (.leaf ⟨3,4,(-7),(-5),(-40040)⟩)))
def leftTreerrlrlr : Cover := .fork ⟨(-1),0,(-3),(-2),(-42500)⟩ 3 (.leaf ⟨(-1),(-1),(-3),(-3),(-44629)⟩) (.fork ⟨(-1),0,(-3),(-2),(-42500)⟩ 2 (.leaf ⟨(-1),(-1),(-2),(-2),(-42500)⟩) (.leaf ⟨0,0,(-3),(-3),(-46641)⟩))
def leftTreerrlrrl : Cover := .fork ⟨(-2),(-1),(-1),0,(-43157)⟩ 3 (.leaf ⟨(-2),(-2),(-1),(-1),(-46883)⟩) (.fork ⟨(-2),(-1),(-1),0,(-43157)⟩ 2 (.leaf ⟨(-2),(-2),0,0,(-45185)⟩) (.leaf ⟨(-1),(-1),(-1),(-1),(-43157)⟩))
def leftTreerrlrrr : Cover := .fork ⟨(-3),(-1),0,4,(-43834)⟩ 4 (.fork ⟨(-2),(-1),0,1,(-47366)⟩ 2 (.leaf ⟨(-2),(-2),1,1,(-47366)⟩) (.leaf ⟨(-1),(-1),0,0,(-47802)⟩)) (.leaf ⟨(-3),(-2),4,4,(-43834)⟩)
def leftTreerrl : Cover := .fork ⟨(-4),0,(-3),4,(-42441)⟩ 25 (.fork ⟨(-4),(-1),(-2),4,(-50506)⟩ 12 (.leaf ⟨(-3),(-1),(-1),3,(-56133)⟩) (.leaf ⟨(-4),(-1),(-2),4,(-50506)⟩)) (.fork ⟨(-3),0,(-3),4,(-42441)⟩ 13 (.fork ⟨(-3),0,(-3),(-2),(-42441)⟩ 6 (.leaf ⟨(-3),(-2),(-3),(-2),(-42441)⟩) leftTreerrlrlr) (.fork ⟨(-3),(-1),(-1),4,(-43157)⟩ 7 leftTreerrlrrl leftTreerrlrrr))
def leftTreerrrllr : Cover := .fork ⟨0,1,(-2),(-1),(-45345)⟩ 3 (.leaf ⟨0,0,(-1),(-1),(-45345)⟩) (.fork ⟨1,1,(-2),(-1),(-46695)⟩ 2 (.leaf ⟨1,1,(-2),(-2),(-46695)⟩) (.leaf ⟨1,1,(-1),(-1),(-51264)⟩))
def leftTreerrrlrr : Cover := .fork ⟨3,4,(-4),(-2),(-42878)⟩ 4 (.leaf ⟨4,4,(-4),(-3),(-42878)⟩) (.leaf ⟨3,4,(-2),(-2),(-49209)⟩)
def leftTreerrrrlr : Cover := .fork ⟨0,4,(-1),2,(-51390)⟩ 3 (.leaf ⟨0,0,2,2,(-53857)⟩) (.leaf ⟨1,4,(-1),1,(-51390)⟩)
def leftTreerrrrrl : Cover := .fork ⟨0,2,(-1),0,(-43072)⟩ 3 (.leaf ⟨0,0,0,0,(-49990)⟩) (.fork ⟨1,2,(-1),0,(-43072)⟩ 2 (.leaf ⟨1,1,0,0,(-49566)⟩) (.leaf ⟨2,2,(-1),(-1),(-43072)⟩))
def leftTreerrrrrr : Cover := .fork ⟨0,2,0,3,(-41374)⟩ 4 (.leaf ⟨2,2,0,1,(-41374)⟩) (.leaf ⟨0,1,2,3,(-47836)⟩)
def leftTreerrr : Cover := .fork ⟨0,4,(-4),3,(-41374)⟩ 26 (.fork ⟨0,4,(-4),(-1),(-42878)⟩ 13 (.fork ⟨0,2,(-4),(-1),(-44688)⟩ 6 (.leaf ⟨0,2,(-4),(-2),(-44688)⟩) leftTreerrrllr) (.fork ⟨2,4,(-4),(-2),(-42878)⟩ 7 (.leaf ⟨2,3,(-4),(-2),(-46502)⟩) leftTreerrrlrr)) (.fork ⟨0,4,(-1),3,(-41374)⟩ 13 (.fork ⟨0,4,(-1),2,(-51390)⟩ 6 (.leaf ⟨0,3,(-1),1,(-55671)⟩) leftTreerrrrlr) (.fork ⟨0,2,(-1),3,(-41374)⟩ 7 leftTreerrrrrl leftTreerrrrrr))
def leftTree : Cover := .fork ⟨(-12),4,(-12),4,(-14845)⟩ 202 (.fork ⟨(-12),(-4),(-12),4,(-14845)⟩ 101 (.fork ⟨(-12),(-4),(-12),(-5),(-14845)⟩ 50 leftTreelll leftTreellr) (.fork ⟨(-11),(-4),(-4),4,(-29396)⟩ 51 leftTreelrl leftTreelrr)) (.fork ⟨(-4),4,(-12),4,(-25785)⟩ 101 (.fork ⟨(-3),4,(-12),(-4),(-25785)⟩ 50 leftTreerll leftTreerlr) (.fork ⟨(-4),4,(-4),4,(-41374)⟩ 51 leftTreerrl leftTreerrr))
def rightTreerlllrr : Cover := .fork ⟨(-5),(-1),(-4),1,128⟩ 3 (.leaf ⟨(-1),(-1),(-4),(-4),(-8633)⟩) (.fork ⟨(-5),(-3),0,1,128⟩ 2 (.leaf ⟨(-5),(-5),1,1,128⟩) (.leaf ⟨(-3),(-3),0,0,(-8595)⟩))
def rightTreerllrlr : Cover := .fork ⟨(-1),1,(-4),(-2),(-6044)⟩ 3 (.leaf ⟨(-1),(-1),(-2),(-2),(-12145)⟩) (.fork ⟨0,1,(-4),(-2),(-6044)⟩ 2 (.leaf ⟨1,1,(-4),(-4),(-6044)⟩) (.leaf ⟨0,0,(-2),(-2),(-19071)⟩))
def rightTreerllrrr : Cover := .fork ⟨1,1,(-2),0,(-4873)⟩ 3 (.leaf ⟨1,1,(-2),(-2),(-4873)⟩) (.fork ⟨1,1,(-1),0,(-5597)⟩ 2 (.leaf ⟨1,1,(-1),(-1),(-5597)⟩) (.leaf ⟨1,1,0,0,(-11694)⟩))
def rightTreerll : Cover := .fork ⟨(-7),1,(-7),1,6501⟩ 24 (.fork ⟨(-7),(-1),(-7),1,6501⟩ 12 (.fork ⟨(-7),(-1),(-7),(-4),6501⟩ 6 (.leaf ⟨(-7),(-5),(-7),(-4),6501⟩) (.leaf ⟨(-2),(-1),(-7),(-5),3402⟩)) (.fork ⟨(-7),(-1),(-4),1,614⟩ 6 (.leaf ⟨(-7),(-6),(-2),0,614⟩) rightTreerlllrr)) (.fork ⟨(-1),1,(-7),0,(-1532)⟩ 12 (.fork ⟨(-1),1,(-7),(-2),(-1532)⟩ 6 (.leaf ⟨0,1,(-7),(-5),(-1532)⟩) rightTreerllrlr) (.fork ⟨(-1),1,(-2),0,(-4873)⟩ 6 (.leaf ⟨(-1),0,(-1),0,(-13789)⟩) rightTreerllrrr))
def rightTreerlrlll : Cover := .fork ⟨(-5),(-4),1,3,(-2988)⟩ 3 (.leaf ⟨(-4),(-4),1,1,(-2988)⟩) (.leaf ⟨(-5),(-5),2,3,(-9092)⟩)
def rightTreerlrllr : Cover := .fork ⟨(-1),(-1),1,3,(-2966)⟩ 3 (.leaf ⟨(-1),(-1),1,1,(-2966)⟩) (.leaf ⟨(-1),(-1),2,3,(-13003)⟩)
def rightTreerlrlrl : Cover := .fork ⟨0,1,1,2,(-9542)⟩ 3 (.leaf ⟨0,0,1,1,(-10598)⟩) (.fork ⟨0,1,1,2,(-9542)⟩ 2 (.leaf ⟨0,0,2,2,(-9542)⟩) (.leaf ⟨1,1,1,1,(-12631)⟩))
def rightTreerlrlrr : Cover := .fork ⟨0,1,3,4,(-11420)⟩ 3 (.leaf ⟨1,1,3,3,(-26105)⟩) (.fork ⟨0,0,3,4,(-11420)⟩ 2 (.leaf ⟨0,0,3,3,(-11420)⟩) (.leaf ⟨0,0,4,4,(-15988)⟩))
def rightTreerlrrlr : Cover := .fork ⟨(-3),(-1),5,8,(-14968)⟩ 3 (.leaf ⟨(-1),(-1),5,5,(-18393)⟩) (.fork ⟨(-3),(-2),8,8,(-14968)⟩ 2 (.leaf ⟨(-3),(-3),8,8,(-14968)⟩) (.leaf ⟨(-2),(-2),8,8,(-18084)⟩))
def rightTreerlrrrl : Cover := .fork ⟨(-1),0,5,6,(-14932)⟩ 3 (.leaf ⟨(-1),(-1),6,6,(-20574)⟩) (.fork ⟨0,0,5,6,(-14932)⟩ 2 (.leaf ⟨0,0,5,5,(-14932)⟩) (.leaf ⟨0,0,6,6,(-17113)⟩))
def rightTreerlrrrr : Cover := .fork ⟨0,1,6,8,(-16576)⟩ 4 (.leaf ⟨0,1,6,7,(-17632)⟩) (.fork ⟨1,1,7,8,(-16576)⟩ 2 (.leaf ⟨1,1,7,7,(-16576)⟩) (.leaf ⟨1,1,8,8,(-18062)⟩))
def rightTreerlr : Cover := .fork ⟨(-5),1,1,8,(-2966)⟩ 25 (.fork ⟨(-5),1,1,4,(-2966)⟩ 12 (.fork ⟨(-5),(-1),1,3,(-2966)⟩ 6 rightTreerlrlll rightTreerlrllr) (.fork ⟨0,1,1,4,(-9542)⟩ 6 rightTreerlrlrl rightTreerlrlrr)) (.fork ⟨(-5),1,5,8,(-14482)⟩ 13 (.fork ⟨(-5),(-1),5,8,(-14482)⟩ 6 (.leaf ⟨(-5),(-4),5,7,(-14482)⟩) rightTreerlrrlr) (.fork ⟨(-1),1,5,8,(-14932)⟩ 7 rightTreerlrrrl rightTreerlrrrr))
def rightTreerrlllr : Cover := .fork ⟨2,5,(-4),(-1),(-10101)⟩ 3 (.leaf ⟨2,2,(-4),(-4),(-18574)⟩) (.fork ⟨2,5,(-4),(-1),(-10101)⟩ 2 (.leaf ⟨2,2,(-1),(-1),(-10101)⟩) (.leaf ⟨5,5,(-4),(-4),(-23768)⟩))
def rightTreerrlrll : Cover := .fork ⟨2,4,0,1,(-9045)⟩ 3 (.leaf ⟨2,2,0,0,(-9045)⟩) (.leaf ⟨2,4,0,1,(-15747)⟩)
def rightTreerrlrrl : Cover := .fork ⟨6,8,(-1),1,(-18356)⟩ 3 (.leaf ⟨6,6,1,1,(-20539)⟩) (.leaf ⟨7,8,(-1),(-1),(-18356)⟩)
def rightTreerrlrrr : Cover := .fork ⟨6,7,(-1),0,(-12144)⟩ 3 (.leaf ⟨6,6,(-1),(-1),(-13200)⟩) (.fork ⟨6,7,0,0,(-12144)⟩ 2 (.leaf ⟨6,6,0,0,(-12144)⟩) (.leaf ⟨7,7,0,0,(-18134)⟩))
def rightTreerrl : Cover := .fork ⟨2,8,(-7),1,(-9045)⟩ 24 (.fork ⟨2,8,(-7),(-1),(-9357)⟩ 12 (.fork ⟨2,6,(-7),(-1),(-9357)⟩ 6 (.leaf ⟨4,6,(-7),(-6),(-9357)⟩) rightTreerrlllr) (.leaf ⟨6,8,(-5),(-2),(-17632)⟩)) (.fork ⟨2,8,(-1),1,(-9045)⟩ 12 (.fork ⟨2,5,(-1),1,(-9045)⟩ 6 rightTreerrlrll (.leaf ⟨5,5,(-1),1,(-14239)⟩)) (.fork ⟨6,8,(-1),1,(-12144)⟩ 6 rightTreerrlrrl rightTreerrlrrr))
def rightTreerrrlll : Cover := .fork ⟨2,3,2,4,(-21140)⟩ 3 (.leaf ⟨3,3,2,2,(-22196)⟩) (.fork ⟨2,3,3,4,(-21140)⟩ 2 (.leaf ⟨2,2,4,4,(-24947)⟩) (.leaf ⟨3,3,3,3,(-21140)⟩))
def rightTreerrrllr : Cover := .fork ⟨3,7,1,4,(-17078)⟩ 3 (.leaf ⟨3,3,4,4,(-28063)⟩) (.fork ⟨6,7,1,4,(-17078)⟩ 2 (.leaf ⟨7,7,1,1,(-17078)⟩) (.leaf ⟨6,6,4,4,(-28041)⟩))
def rightTreerrrlrl : Cover := .fork ⟨7,8,1,2,(-22646)⟩ 3 (.leaf ⟨7,7,2,2,(-26107)⟩) (.fork ⟨8,8,1,2,(-22646)⟩ 2 (.leaf ⟨8,8,1,1,(-23702)⟩) (.leaf ⟨8,8,2,2,(-22646)⟩))
def rightTreerrrlrr : Cover := .fork ⟨7,8,3,4,(-21475)⟩ 3 (.leaf ⟨7,7,3,3,(-25051)⟩) (.fork ⟨8,8,3,4,(-21475)⟩ 2 (.leaf ⟨8,8,3,3,(-21590)⟩) (.leaf ⟨8,8,4,4,(-21475)⟩))
def rightTreerrrrll : Cover := .fork ⟨2,3,5,7,(-16474)⟩ 3 (.leaf ⟨3,3,5,5,(-19969)⟩) (.fork ⟨2,3,6,7,(-16474)⟩ 2 (.leaf ⟨2,2,7,7,(-16474)⟩) (.leaf ⟨3,3,6,6,(-20693)⟩))
def rightTreerrrrlr : Cover := .fork ⟨2,3,7,8,(-15418)⟩ 3 (.leaf ⟨2,2,8,8,(-15418)⟩) (.fork ⟨3,3,7,8,(-18534)⟩ 2 (.leaf ⟨3,3,7,7,(-19590)⟩) (.leaf ⟨3,3,8,8,(-18534)⟩))
def rightTreerrrrrl : Cover := .fork ⟨5,6,7,8,(-18512)⟩ 3 (.leaf ⟨5,5,8,8,(-21973)⟩) (.leaf ⟨6,6,7,8,(-18512)⟩)
def rightTreerrr : Cover := .fork ⟨2,8,1,8,(-15418)⟩ 25 (.fork ⟨2,8,1,4,(-17078)⟩ 12 (.fork ⟨2,7,1,4,(-17078)⟩ 6 rightTreerrrlll rightTreerrrllr) (.fork ⟨7,8,1,4,(-21475)⟩ 6 rightTreerrrlrl rightTreerrrlrr)) (.fork ⟨2,8,5,8,(-15418)⟩ 13 (.fork ⟨2,3,5,8,(-15418)⟩ 6 rightTreerrrrll rightTreerrrrlr) (.fork ⟨5,8,5,8,(-18512)⟩ 7 rightTreerrrrrl (.leaf ⟨7,8,5,6,(-20419)⟩)))
def rightTree : Cover := .fork ⟨(-7),8,(-7),8,6501⟩ 195 (.leaf ⟨(-7),8,(-7),8,(-54488)⟩) (.fork ⟨(-7),8,(-7),8,6501⟩ 98 (.fork ⟨(-7),1,(-7),8,6501⟩ 49 rightTreerll rightTreerlr) (.fork ⟨2,8,(-7),8,(-9045)⟩ 49 rightTreerrl rightTreerrr))
theorem compactDualGeometry : certified 24 8192 54230 leftTree rightTree=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
def leftMark(s t:Cell): Mark := ⟨(-4)+x0 s+x0 t,(-4)+y0 s+y0 t,fees 14 s+fees 74 t⟩
theorem leftDomain : (places 14).all (fun s=>(places 74).all (fun t=>member leftTree (leftMark s t)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
def rightMark(s t:Cell): Mark := ⟨0+x0 s+x0 t,0+y0 s+y0 t,fees 29 s+fees 44 t⟩
theorem rightDomain : (places 29).all (fun s=>(places 44).all (fun t=>member rightTree (rightMark s t)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 54230+(donors.map (fun i=>fees i (q i))).sum ≤ 8192*(((-4)+(donors.map (fun i=>x0 (q i))).sum)^2+((-4)+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have lefts:q 14∈places 14:=List.mem_toFinset.mp (held 14 (by decide))
 have leftt:q 74∈places 74:=List.mem_toFinset.mp (held 74 (by decide))
 have leftGood:member leftTree (leftMark (q 14) (q 74))=true:=(List.all_eq_true.mp (List.all_eq_true.mp leftDomain _ lefts) _ leftt)
 have rights:q 29∈places 29:=List.mem_toFinset.mp (held 29 (by decide))
 have rightt:q 44∈places 44:=List.mem_toFinset.mp (held 44 (by decide))
 have rightGood:member rightTree (rightMark (q 29) (q 44))=true:=(List.all_eq_true.mp (List.all_eq_true.mp rightDomain _ rights) _ rightt)
 have paid:=certificateSound 24 8192 54230 (by decide) leftTree rightTree _ _ leftGood rightGood compactDualGeometry
 simp only [priced,leftMark,rightMark] at paid
 simp only [donors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 nlinarith only [paid]

theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 15+15361+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 15:=by
 have shape:labels 15=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 15 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins (-4) (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 15 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins (-4) (by decide +kernel)
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 15 i s=(if i∈donors then fees i s else 0):=by decide +kernel
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 15 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 15 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 15) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 15 chart.scale (chart.low 15) 15361 8192 (-4) (-4) q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 15+15361=54230:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D15
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
open OriginalGridIntegerCover
def leftTreelll : Cover := .fork ⟨(-2),(-1),(-2),(-2),(-46362)⟩ 2 (.leaf ⟨(-2),(-2),(-2),(-2),(-59348)⟩) (.leaf ⟨(-1),(-1),(-2),(-2),(-46362)⟩)
def leftTreellr : Cover := .fork ⟨(-3),(-2),(-1),0,(-36824)⟩ 3 (.leaf ⟨(-2),(-2),(-1),(-1),(-46579)⟩) (.fork ⟨(-3),(-2),0,0,(-36824)⟩ 2 (.leaf ⟨(-3),(-3),0,0,(-36824)⟩) (.leaf ⟨(-2),(-2),0,0,(-61233)⟩))
def leftTreelrl : Cover := .fork ⟨0,1,(-3),(-2),(-46346)⟩ 3 (.leaf ⟨0,0,(-3),(-3),(-86072)⟩) (.fork ⟨0,1,(-2),(-2),(-46346)⟩ 2 (.leaf ⟨0,0,(-2),(-2),(-61233)⟩) (.leaf ⟨1,1,(-2),(-2),(-46346)⟩))
def leftTreelrr : Cover := .fork ⟨2,2,(-2),0,(-46547)⟩ 3 (.leaf ⟨2,2,(-2),(-2),(-59511)⟩) (.fork ⟨2,2,(-1),0,(-46547)⟩ 2 (.leaf ⟨2,2,(-1),(-1),(-46547)⟩) (.leaf ⟨2,2,0,0,(-61233)⟩))
def leftTreerlr : Cover := .fork ⟨0,0,2,4,(-61233)⟩ 3 (.leaf ⟨0,0,4,4,(-611071)⟩) (.leaf ⟨0,0,2,3,(-61233)⟩)
def leftTreerrl : Cover := .fork ⟨(-2),(-1),1,2,(-46997)⟩ 3 (.leaf ⟨(-2),(-2),1,1,(-46997)⟩) (.fork ⟨(-2),(-1),2,2,(-47198)⟩ 2 (.leaf ⟨(-2),(-2),2,2,(-60223)⟩) (.leaf ⟨(-1),(-1),2,2,(-47198)⟩))
def leftTreerrr : Cover := .fork ⟨1,2,1,2,(-46997)⟩ 3 (.leaf ⟨2,2,1,1,(-46997)⟩) (.fork ⟨1,2,2,2,(-47182)⟩ 2 (.leaf ⟨1,1,2,2,(-47182)⟩) (.leaf ⟨2,2,2,2,(-60387)⟩))
def leftTree : Cover := .fork ⟨(-3),4,(-3),4,(-36824)⟩ 22 (.fork ⟨(-3),2,(-3),0,(-36824)⟩ 11 (.fork ⟨(-3),(-1),(-2),0,(-36824)⟩ 5 leftTreelll leftTreellr) (.fork ⟨0,2,(-3),0,(-46346)⟩ 6 leftTreelrl leftTreelrr)) (.fork ⟨(-2),4,0,4,(-46997)⟩ 11 (.fork ⟨0,4,0,4,(-61233)⟩ 5 (.leaf ⟨3,4,0,0,(-86909)⟩) leftTreerlr) (.fork ⟨(-2),2,1,2,(-46997)⟩ 6 leftTreerrl leftTreerrr))
def rightTreelll : Cover := .fork ⟨(-5),0,(-6),(-3),25399⟩ 18 (.fork ⟨(-5),(-3),(-6),(-3),25399⟩ 9 (.leaf ⟨(-5),(-3),(-6),(-4),11163⟩) (.fork ⟨(-5),(-3),(-4),(-3),25399⟩ 5 (.leaf ⟨(-5),(-4),(-4),(-3),23834⟩) (.leaf ⟨(-4),(-3),(-4),(-3),25399⟩))) (.fork ⟨(-2),0,(-6),(-4),25399⟩ 9 (.leaf ⟨(-2),0,(-6),(-5),25399⟩) (.leaf ⟨(-2),0,(-5),(-4),23653⟩))
def rightTreellrrlr : Cover := .fork ⟨(-3),(-1),(-2),(-1),22681⟩ 3 (.leaf ⟨(-3),(-3),(-1),(-1),10288⟩) (.fork ⟨(-2),(-1),(-2),(-2),22681⟩ 2 (.leaf ⟨(-2),(-2),(-2),(-2),22681⟩) (.leaf ⟨(-1),(-1),(-2),(-2),(-1659)⟩))
def rightTreellrrrr : Cover := .fork ⟨(-2),(-1),(-1),0,24559⟩ 3 (.leaf ⟨(-1),(-1),(-1),(-1),10107⟩) (.fork ⟨(-2),(-1),0,0,24559⟩ 2 (.leaf ⟨(-2),(-2),0,0,22586⟩) (.leaf ⟨(-1),(-1),0,0,24559⟩))
def rightTreellr : Cover := .fork ⟨(-6),(-1),(-3),0,25377⟩ 19 (.fork ⟨(-6),(-3),(-2),0,25377⟩ 9 (.leaf ⟨(-6),(-3),(-2),(-2),24505⟩) (.fork ⟨(-6),(-4),(-1),0,25377⟩ 5 (.leaf ⟨(-6),(-6),(-1),0,25377⟩) (.leaf ⟨(-5),(-4),(-1),0,10269⟩))) (.fork ⟨(-3),(-1),(-3),0,25218⟩ 10 (.fork ⟨(-3),(-1),(-3),(-1),25218⟩ 5 (.leaf ⟨(-2),(-1),(-3),(-3),25218⟩) rightTreellrrlr) (.fork ⟨(-3),(-1),(-1),0,24559⟩ 5 (.leaf ⟨(-3),(-2),(-1),0,(-2293)⟩) rightTreellrrrr))
def rightTreelrl : Cover := .fork ⟨1,6,(-6),(-3),25218⟩ 18 (.leaf ⟨1,3,(-6),(-3),25218⟩) (.leaf ⟨3,6,(-5),(-3),25011⟩)
def rightTreelrrlll : Cover := .fork ⟨0,0,(-2),(-1),25011⟩ 2 (.leaf ⟨0,0,(-2),(-2),23446⟩) (.leaf ⟨0,0,(-1),(-1),25011⟩)
def rightTreelrrllr : Cover := .fork ⟨1,2,(-2),(-2),22999⟩ 2 (.leaf ⟨1,1,(-2),(-2),(-2381)⟩) (.leaf ⟨2,2,(-2),(-2),22999⟩)
def rightTreelrrlrl : Cover := .fork ⟨0,1,(-1),0,23029⟩ 2 (.leaf ⟨1,1,(-1),(-1),10358⟩) (.leaf ⟨0,0,0,0,23029⟩)
def rightTreelrrlrr : Cover := .fork ⟨1,2,(-1),0,24378⟩ 3 (.leaf ⟨2,2,(-1),(-1),(-2457)⟩) (.fork ⟨1,2,0,0,24378⟩ 2 (.leaf ⟨1,1,0,0,24378⟩) (.leaf ⟨2,2,0,0,22202⟩))
def rightTreelrrrlr : Cover := .fork ⟨3,4,(-1),0,9943⟩ 3 (.leaf ⟨3,3,(-1),(-1),9943⟩) (.leaf ⟨3,4,(-1),0,(-10767)⟩)
def rightTreelrr : Cover := .fork ⟨0,7,(-2),0,25011⟩ 19 (.fork ⟨0,2,(-2),0,25011⟩ 9 (.fork ⟨0,2,(-2),(-1),25011⟩ 4 rightTreelrrlll rightTreelrrllr) (.fork ⟨0,2,(-1),0,24378⟩ 5 rightTreelrrlrl rightTreelrrlrr)) (.fork ⟨3,7,(-2),0,24594⟩ 10 (.fork ⟨3,4,(-2),0,24594⟩ 5 (.leaf ⟨3,4,(-2),(-2),24594⟩) rightTreelrrrlr) (.leaf ⟨5,7,(-2),(-1),24174⟩))
def rightTreerllrll : Cover := .fork ⟨(-3),(-2),1,2,24537⟩ 2 (.leaf ⟨(-2),(-2),1,1,(-2462)⟩) (.leaf ⟨(-3),(-3),2,2,24537⟩)
def rightTreerllrrr : Cover := .fork ⟨(-2),0,2,3,23926⟩ 3 (.leaf ⟨(-2),(-2),3,3,23926⟩) (.fork ⟨(-1),0,2,2,22105⟩ 2 (.leaf ⟨(-1),(-1),2,2,(-2535)⟩) (.leaf ⟨0,0,2,2,22105⟩))
def rightTreerll : Cover := .fork ⟨(-6),0,1,3,24594⟩ 18 (.leaf ⟨(-6),(-3),1,3,24505⟩) (.fork ⟨(-3),0,1,3,24594⟩ 9 (.fork ⟨(-3),0,1,2,24594⟩ 4 rightTreerllrll (.leaf ⟨(-1),0,1,1,24594⟩)) (.fork ⟨(-3),0,2,3,23926⟩ 5 (.leaf ⟨(-3),(-2),2,3,22361⟩) rightTreerllrrr))
def rightTreerlr : Cover := .fork ⟨(-5),0,3,7,23665⟩ 19 (.fork ⟨(-5),0,3,5,23665⟩ 9 (.leaf ⟨(-5),(-3),4,5,23665⟩) (.fork ⟨(-3),0,3,5,21489⟩ 5 (.leaf ⟨(-2),(-1),3,4,21489⟩) (.leaf ⟨(-3),0,4,5,9034⟩))) (.leaf ⟨(-3),0,5,7,23305⟩)
def rightTreerrllll : Cover := .fork ⟨1,2,1,1,9900⟩ 2 (.leaf ⟨1,1,1,1,9900⟩) (.leaf ⟨2,2,1,1,(-2625)⟩)
def rightTreerrlllr : Cover := .fork ⟨3,4,0,1,9527⟩ 2 (.leaf ⟨4,4,0,0,(-31242)⟩) (.leaf ⟨3,3,1,1,9527⟩)
def rightTreerrllrl : Cover := .fork ⟨1,1,2,3,9483⟩ 2 (.leaf ⟨1,1,2,2,(-3256)⟩) (.leaf ⟨1,1,3,3,9483⟩)
def rightTreerrllrr : Cover := .fork ⟨2,3,2,3,24171⟩ 3 (.leaf ⟨2,2,2,2,22198⟩) (.fork ⟨2,3,2,3,24171⟩ 2 (.leaf ⟨3,3,2,2,24171⟩) (.leaf ⟨2,2,3,3,23308⟩))
def rightTreerrlrrr : Cover := .fork ⟨4,6,1,2,23757⟩ 3 (.leaf ⟨4,4,2,2,21995⟩) (.leaf ⟨6,6,1,2,23757⟩)
def rightTreerrl : Cover := .fork ⟨1,8,0,3,24171⟩ 19 (.fork ⟨1,4,0,3,24171⟩ 9 (.fork ⟨1,4,0,1,9900⟩ 4 rightTreerrllll rightTreerrlllr) (.fork ⟨1,3,2,3,24171⟩ 5 rightTreerrllrl rightTreerrllrr)) (.fork ⟨4,8,0,2,23757⟩ 10 (.leaf ⟨4,8,0,2,(-3420)⟩) (.fork ⟨4,6,0,2,23757⟩ 5 (.leaf ⟨5,6,0,1,22611⟩) rightTreerrlrrr))
def rightTreerrr : Cover := .fork ⟨0,6,3,8,23754⟩ 19 (.fork ⟨1,6,3,4,23754⟩ 9 (.leaf ⟨1,3,3,4,23754⟩) (.leaf ⟨4,6,3,4,23089⟩)) (.leaf ⟨0,4,5,8,23086⟩)
def rightTree : Cover := .fork ⟨(-6),8,(-6),8,25399⟩ 149 (.fork ⟨(-6),7,(-6),0,25399⟩ 74 (.fork ⟨(-6),0,(-6),0,25399⟩ 37 rightTreelll rightTreellr) (.fork ⟨0,7,(-6),0,25218⟩ 37 rightTreelrl rightTreelrr)) (.fork ⟨(-6),8,0,8,24594⟩ 75 (.fork ⟨(-6),0,1,7,24594⟩ 37 rightTreerll rightTreerlr) (.fork ⟨0,8,0,8,24171⟩ 38 rightTreerrl rightTreerrr))
theorem compactDualGeometry : certified 24 22528 37150 leftTree rightTree=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
def leftMark(s:Cell): Mark := ⟨0+x0 s,0+y0 s,fees 22 s⟩
theorem leftDomain : (places 22).all (fun s=>member leftTree (leftMark s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
def rightMark(s t:Cell): Mark := ⟨0+x0 s+x0 t,0+y0 s+y0 t,fees 45 s+fees 68 t⟩
theorem rightDomain : (places 45).all (fun s=>(places 68).all (fun t=>member rightTree (rightMark s t)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 37150+(donors.map (fun i=>fees i (q i))).sum ≤ 22528*((0+(donors.map (fun i=>x0 (q i))).sum)^2+(0+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have lefts:q 22∈places 22:=List.mem_toFinset.mp (held 22 (by decide))
 have leftGood:member leftTree (leftMark (q 22))=true:=(List.all_eq_true.mp leftDomain _ lefts)
 have rights:q 45∈places 45:=List.mem_toFinset.mp (held 45 (by decide))
 have rightt:q 68∈places 68:=List.mem_toFinset.mp (held 68 (by decide))
 have rightGood:member rightTree (rightMark (q 45) (q 68))=true:=(List.all_eq_true.mp (List.all_eq_true.mp rightDomain _ rights) _ rightt)
 have paid:=certificateSound 24 22528 37150 (by decide) leftTree rightTree _ _ leftGood rightGood compactDualGeometry
 simp only [priced,leftMark,rightMark] at paid
 simp only [donors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 nlinarith only [paid]

theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 23+59442+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 23:=by
 have shape:labels 23=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 23 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 23 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 23 i s=(if i∈donors then fees i s else 0):=by decide +kernel
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 23 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 23 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 23) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 23 chart.scale (chart.low 23) 59442 22528 0 0 q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 23+59442=37150:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D23
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
open OriginalGridIntegerCover
def leftTreelll : Cover := .fork ⟨(-3),(-2),(-3),(-1),(-29936)⟩ 3 (.leaf ⟨(-2),(-2),(-3),(-3),(-53146)⟩) (.leaf ⟨(-3),(-3),(-2),(-1),(-29936)⟩)
def leftTreellr : Cover := .fork ⟨(-2),0,(-3),(-2),(-32702)⟩ 3 (.leaf ⟨(-2),(-2),(-2),(-2),(-81822)⟩) (.fork ⟨(-1),0,(-3),(-3),(-32702)⟩ 2 (.leaf ⟨(-1),(-1),(-3),(-3),(-32702)⟩) (.leaf ⟨0,0,(-3),(-3),(-49379)⟩))
def leftTreelrl : Cover := .fork ⟨(-3),(-3),0,2,(-32624)⟩ 3 (.leaf ⟨(-3),(-3),0,0,(-48728)⟩) (.fork ⟨(-3),(-3),1,2,(-32624)⟩ 2 (.leaf ⟨(-3),(-3),2,2,(-54350)⟩) (.leaf ⟨(-3),(-3),1,1,(-32624)⟩))
def leftTreelrr : Cover := .fork ⟨(-2),0,2,3,(-32498)⟩ 4 (.fork ⟨(-2),(-2),2,3,(-54497)⟩ 2 (.leaf ⟨(-2),(-2),2,2,(-81861)⟩) (.leaf ⟨(-2),(-2),3,3,(-54497)⟩)) (.fork ⟨(-1),0,3,3,(-32498)⟩ 2 (.leaf ⟨(-1),(-1),3,3,(-32498)⟩) (.leaf ⟨0,0,3,3,(-48965)⟩))
def leftTreerll : Cover := .fork ⟨1,2,(-3),(-2),(-32883)⟩ 3 (.leaf ⟨2,2,(-2),(-2),(-82017)⟩) (.fork ⟨1,2,(-3),(-3),(-32883)⟩ 2 (.leaf ⟨2,2,(-3),(-3),(-53564)⟩) (.leaf ⟨1,1,(-3),(-3),(-32883)⟩))
def leftTreerlr : Cover := .fork ⟨3,3,(-2),0,(-32604)⟩ 3 (.leaf ⟨3,3,(-2),(-2),(-53576)⟩) (.fork ⟨3,3,(-1),0,(-32604)⟩ 2 (.leaf ⟨3,3,(-1),(-1),(-32604)⟩) (.leaf ⟨3,3,0,0,(-49613)⟩))
def leftTreerrl : Cover := .fork ⟨0,2,2,4,(-32717)⟩ 3 (.leaf ⟨0,0,4,4,(-157171)⟩) (.fork ⟨1,2,2,3,(-32717)⟩ 2 (.leaf ⟨2,2,2,2,(-82057)⟩) (.leaf ⟨1,1,3,3,(-32717)⟩))
def leftTreerrr : Cover := .fork ⟨2,4,0,3,(-32535)⟩ 4 (.fork ⟨2,4,0,3,(-54660)⟩ 2 (.leaf ⟨4,4,0,0,(-152627)⟩) (.leaf ⟨2,2,3,3,(-54660)⟩)) (.fork ⟨3,3,1,2,(-32535)⟩ 2 (.leaf ⟨3,3,2,2,(-54581)⟩) (.leaf ⟨3,3,1,1,(-32535)⟩))
def leftTree : Cover := .fork ⟨(-3),4,(-3),4,(-29936)⟩ 26 (.fork ⟨(-3),0,(-3),3,(-29936)⟩ 13 (.fork ⟨(-3),0,(-3),(-1),(-29936)⟩ 6 leftTreelll leftTreellr) (.fork ⟨(-3),0,0,3,(-32498)⟩ 7 leftTreelrl leftTreelrr)) (.fork ⟨0,4,(-3),4,(-32535)⟩ 13 (.fork ⟨1,3,(-3),0,(-32604)⟩ 6 leftTreerll leftTreerlr) (.fork ⟨0,4,0,4,(-32535)⟩ 7 leftTreerrl leftTreerrr))
def rightTreelllrrr : Cover := .fork ⟨(-6),(-5),(-4),(-1),(-44712)⟩ 4 (.leaf ⟨(-6),(-6),(-4),(-3),(-44712)⟩) (.leaf ⟨(-6),(-5),(-2),(-1),(-49747)⟩)
def rightTreelll : Cover := .fork ⟨(-8),(-4),(-8),(-1),(-12820)⟩ 25 (.fork ⟨(-8),(-4),(-8),(-4),(-12820)⟩ 12 (.fork ⟨(-8),(-5),(-7),(-4),(-12820)⟩ 6 (.leaf ⟨(-7),(-5),(-7),(-4),(-50169)⟩) (.leaf ⟨(-8),(-6),(-6),(-4),(-12820)⟩)) (.leaf ⟨(-5),(-4),(-8),(-5),(-29343)⟩)) (.fork ⟨(-8),(-5),(-4),(-1),(-33021)⟩ 13 (.leaf ⟨(-7),(-5),(-4),(-1),(-119872)⟩) (.fork ⟨(-8),(-5),(-4),(-1),(-33021)⟩ 7 (.leaf ⟨(-8),(-8),(-3),(-1),(-33021)⟩) rightTreelllrrr))
def rightTreellrllr : Cover := .fork ⟨(-4),(-3),(-6),(-4),(-17443)⟩ 3 (.leaf ⟨(-4),(-4),(-4),(-4),(-92096)⟩) (.leaf ⟨(-3),(-3),(-6),(-5),(-17443)⟩)
def rightTreellrlrr : Cover := .fork ⟨(-2),(-1),(-7),(-5),(-22296)⟩ 4 (.leaf ⟨(-2),(-1),(-7),(-6),(-22296)⟩) (.leaf ⟨(-2),(-1),(-5),(-5),(-42497)⟩)
def rightTreellrrrl : Cover := .fork ⟨(-4),(-3),(-3),(-2),(-44439)⟩ 3 (.leaf ⟨(-4),(-4),(-3),(-3),(-56601)⟩) (.fork ⟨(-4),(-3),(-3),(-2),(-44439)⟩ 2 (.leaf ⟨(-4),(-4),(-2),(-2),(-61636)⟩) (.leaf ⟨(-3),(-3),(-3),(-3),(-44439)⟩))
def rightTreellrrrr : Cover := .fork ⟨(-3),(-2),(-3),(-1),(-49292)⟩ 4 (.fork ⟨(-3),(-2),(-3),(-2),(-49292)⟩ 2 (.leaf ⟨(-3),(-3),(-2),(-2),(-49474)⟩) (.leaf ⟨(-2),(-2),(-3),(-3),(-49292)⟩)) (.fork ⟨(-3),(-2),(-2),(-1),(-54327)⟩ 2 (.leaf ⟨(-3),(-3),(-1),(-1),(-69954)⟩) (.leaf ⟨(-2),(-2),(-2),(-2),(-54327)⟩))
def rightTreellr : Cover := .fork ⟨(-4),0,(-8),(-1),(-17443)⟩ 26 (.fork ⟨(-4),0,(-8),(-4),(-17443)⟩ 13 (.fork ⟨(-4),(-2),(-8),(-4),(-17443)⟩ 6 (.leaf ⟨(-3),(-2),(-8),(-7),(-41232)⟩) rightTreellrllr) (.fork ⟨(-2),0,(-8),(-5),(-22296)⟩ 7 (.leaf ⟨(-2),0,(-8),(-7),(-29070)⟩) rightTreellrlrr)) (.fork ⟨(-4),(-1),(-4),(-1),(-44439)⟩ 13 (.leaf ⟨(-4),(-1),(-4),(-1),(-79934)⟩) (.fork ⟨(-4),(-2),(-3),(-1),(-44439)⟩ 7 rightTreellrrrl rightTreellrrrr))
def rightTreelrllrl : Cover := .fork ⟨(-5),(-4),0,1,(-33103)⟩ 3 (.leaf ⟨(-4),(-4),1,1,(-78598)⟩) (.fork ⟨(-5),(-4),0,1,(-33103)⟩ 2 (.leaf ⟨(-5),(-5),1,1,(-58825)⟩) (.leaf ⟨(-4),(-4),0,0,(-33103)⟩))
def rightTreelrllrr : Cover := .fork ⟨(-6),(-4),2,3,(-32536)⟩ 4 (.leaf ⟨(-6),(-5),2,3,(-41249)⟩) (.leaf ⟨(-5),(-4),2,3,(-32536)⟩)
def rightTreelrlrll : Cover := .fork ⟨(-3),(-2),(-1),1,(-52876)⟩ 3 (.leaf ⟨(-2),(-2),(-1),(-1),(-57792)⟩) (.fork ⟨(-3),(-3),0,1,(-52876)⟩ 2 (.leaf ⟨(-3),(-3),0,0,(-52876)⟩) (.leaf ⟨(-3),(-3),1,1,(-69885)⟩))
def rightTreelrlrlr : Cover := .fork ⟨(-2),(-1),(-1),0,(-44163)⟩ 3 (.leaf ⟨(-2),(-2),0,0,(-44163)⟩) (.fork ⟨(-1),(-1),(-1),0,(-46278)⟩ 2 (.leaf ⟨(-1),(-1),(-1),(-1),(-62645)⟩) (.leaf ⟨(-1),(-1),0,0,(-46278)⟩))
def rightTreelrlrrl : Cover := .fork ⟨(-3),(-1),1,3,(-66274)⟩ 3 (.leaf ⟨(-2),(-2),1,1,(-136615)⟩) (.fork ⟨(-3),(-1),1,3,(-66274)⟩ 2 (.leaf ⟨(-3),(-3),3,3,(-119467)⟩) (.leaf ⟨(-1),(-1),1,1,(-66274)⟩))
def rightTreelrlrrr : Cover := .fork ⟨(-4),(-2),2,3,(-28925)⟩ 4 (.leaf ⟨(-4),(-3),2,3,(-52737)⟩) (.fork ⟨(-2),(-2),2,3,(-28925)⟩ 2 (.leaf ⟨(-2),(-2),2,2,(-28925)⟩) (.leaf ⟨(-2),(-2),3,3,(-49126)⟩))
def rightTreelrl : Cover := .fork ⟨(-8),(-1),(-1),3,(-21476)⟩ 26 (.fork ⟨(-8),(-4),0,3,(-21476)⟩ 13 (.leaf ⟨(-8),(-6),0,3,(-21476)⟩) (.fork ⟨(-6),(-4),0,3,(-32536)⟩ 7 rightTreelrllrl rightTreelrllrr)) (.fork ⟨(-4),(-1),(-1),3,(-28925)⟩ 13 (.fork ⟨(-3),(-1),(-1),1,(-44163)⟩ 6 rightTreelrlrll rightTreelrlrlr) (.fork ⟨(-4),(-1),1,3,(-28925)⟩ 7 rightTreelrlrrl rightTreelrlrrr))
def rightTreelrr : Cover := .fork ⟨(-7),(-1),4,8,(-48472)⟩ 26 (.fork ⟨(-7),(-4),4,7,(-48472)⟩ 13 (.leaf ⟨(-7),(-5),4,6,(-48472)⟩) (.leaf ⟨(-5),(-4),4,7,(-59532)⟩)) (.leaf ⟨(-4),(-1),4,8,(-50311)⟩)
def rightTreerlllrr : Cover := .fork ⟨0,3,(-6),(-4),(-33323)⟩ 4 (.fork ⟨0,2,(-6),(-4),(-33323)⟩ 2 (.leaf ⟨0,0,(-4),(-4),(-33323)⟩) (.leaf ⟨2,2,(-6),(-6),(-44950)⟩)) (.leaf ⟨2,3,(-6),(-5),(-58420)⟩)
def rightTreerllrrl : Cover := .fork ⟨0,1,(-3),(-1),(-37884)⟩ 3 (.leaf ⟨0,0,(-3),(-3),(-53524)⟩) (.leaf ⟨0,1,(-1),(-1),(-37884)⟩)
def rightTreerllrrr : Cover := .fork ⟨2,3,(-3),(-2),(-40869)⟩ 4 (.fork ⟨3,3,(-3),(-2),(-60642)⟩ 2 (.leaf ⟨3,3,(-3),(-3),(-69284)⟩) (.leaf ⟨3,3,(-2),(-2),(-60642)⟩)) (.fork ⟨2,2,(-3),(-2),(-40869)⟩ 2 (.leaf ⟨2,2,(-3),(-3),(-49511)⟩) (.leaf ⟨2,2,(-2),(-2),(-40869)⟩))
def rightTreerll : Cover := .fork ⟨0,3,(-8),(-1),(-33323)⟩ 26 (.fork ⟨0,3,(-8),(-4),(-33323)⟩ 13 (.leaf ⟨1,3,(-8),(-7),(-37468)⟩) (.fork ⟨0,3,(-6),(-4),(-33323)⟩ 7 (.leaf ⟨0,3,(-6),(-5),(-70672)⟩) rightTreerlllrr)) (.fork ⟨0,3,(-4),(-1),(-37884)⟩ 13 (.leaf ⟨0,3,(-4),(-2),(-75233)⟩) (.fork ⟨0,3,(-3),(-1),(-37884)⟩ 7 rightTreerllrrl rightTreerllrrr))
def rightTreerlr : Cover := .fork ⟨4,8,(-8),(-1),(-42321)⟩ 26 (.leaf ⟨4,7,(-8),(-4),(-42321)⟩) (.fork ⟨4,8,(-4),(-1),(-49267)⟩ 13 (.fork ⟨4,6,(-3),(-2),(-49267)⟩ 6 (.leaf ⟨4,5,(-3),(-2),(-50118)⟩) (.leaf ⟨5,6,(-3),(-2),(-49267)⟩)) (.leaf ⟨7,8,(-4),(-1),(-65998)⟩))
def rightTreerrllll : Cover := .fork ⟨0,1,0,1,(-29242)⟩ 3 (.leaf ⟨1,1,0,0,(-60325)⟩) (.leaf ⟨0,0,0,1,(-29242)⟩)
def rightTreerrlllr : Cover := .fork ⟨0,1,1,3,(-56238)⟩ 3 (.leaf ⟨1,1,1,1,(-66627)⟩) (.fork ⟨0,0,2,3,(-56238)⟩ 2 (.leaf ⟨0,0,2,2,(-64880)⟩) (.leaf ⟨0,0,3,3,(-56238)⟩))
def rightTreerrllrr : Cover := .fork ⟨2,3,0,2,(-52561)⟩ 4 (.fork ⟨2,3,0,0,(-52561)⟩ 2 (.leaf ⟨2,2,0,0,(-52561)⟩) (.leaf ⟨3,3,0,0,(-56010)⟩)) (.fork ⟨2,3,2,2,(-62158)⟩ 2 (.leaf ⟨2,2,2,2,(-62158)⟩) (.leaf ⟨3,3,2,2,(-72553)⟩))
def rightTreerrlrlr : Cover := .fork ⟨0,2,3,4,(-61273)⟩ 3 (.leaf ⟨0,0,4,4,(-61273)⟩) (.fork ⟨1,2,3,4,(-62180)⟩ 2 (.leaf ⟨1,1,4,4,(-78233)⟩) (.leaf ⟨2,2,3,3,(-62180)⟩))
def rightTreerrl : Cover := .fork ⟨0,3,0,8,(-29242)⟩ 26 (.fork ⟨0,3,0,3,(-29242)⟩ 13 (.fork ⟨0,1,0,3,(-29242)⟩ 6 rightTreerrllll rightTreerrlllr) (.fork ⟨1,3,0,2,(-52561)⟩ 7 (.leaf ⟨1,3,1,2,(-77687)⟩) rightTreerrllrr)) (.fork ⟨0,3,3,8,(-54151)⟩ 13 (.fork ⟨0,3,3,4,(-61273)⟩ 6 (.leaf ⟨1,3,3,4,(-81953)⟩) rightTreerrlrlr) (.leaf ⟨0,3,4,8,(-54151)⟩))
def rightTreerrrlll : Cover := .fork ⟨4,5,0,1,(-48950)⟩ 3 (.leaf ⟨4,4,1,1,(-136715)⟩) (.fork ⟨4,5,0,1,(-48950)⟩ 2 (.leaf ⟨5,5,1,1,(-74076)⟩) (.leaf ⟨4,4,0,0,(-48950)⟩))
def rightTreerrr : Cover := .fork ⟨3,8,0,8,(-48950)⟩ 26 (.fork ⟨4,8,0,4,(-48950)⟩ 13 (.fork ⟨4,5,0,4,(-48950)⟩ 6 rightTreerrrlll (.leaf ⟨4,5,2,4,(-73240)⟩)) (.leaf ⟨5,8,0,3,(-61917)⟩)) (.leaf ⟨3,8,4,8,(-61600)⟩)
def rightTree : Cover := .fork ⟨(-8),8,(-8),8,(-12820)⟩ 207 (.fork ⟨(-8),0,(-8),8,(-12820)⟩ 103 (.fork ⟨(-8),0,(-8),(-1),(-12820)⟩ 51 rightTreelll rightTreellr) (.fork ⟨(-8),(-1),(-1),8,(-21476)⟩ 52 rightTreelrl rightTreelrr)) (.fork ⟨0,8,(-8),8,(-29242)⟩ 104 (.fork ⟨0,8,(-8),(-1),(-33323)⟩ 52 rightTreerll rightTreerlr) (.fork ⟨0,8,0,8,(-29242)⟩ 52 rightTreerrl rightTreerrr))
theorem compactDualGeometry : certified 24 20480 102489 leftTree rightTree=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
def leftMark(s:Cell): Mark := ⟨0+x0 s,0+y0 s,fees 24 s⟩
theorem leftDomain : (places 24).all (fun s=>member leftTree (leftMark s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
def rightMark(s t:Cell): Mark := ⟨0+x0 s+x0 t,0+y0 s+y0 t,fees 49 s+fees 74 t⟩
theorem rightDomain : (places 49).all (fun s=>(places 74).all (fun t=>member rightTree (rightMark s t)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates OriginalGridIntegerCover
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 102489+(donors.map (fun i=>fees i (q i))).sum ≤ 20480*((0+(donors.map (fun i=>x0 (q i))).sum)^2+(0+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have lefts:q 24∈places 24:=List.mem_toFinset.mp (held 24 (by decide))
 have leftGood:member leftTree (leftMark (q 24))=true:=(List.all_eq_true.mp leftDomain _ lefts)
 have rights:q 49∈places 49:=List.mem_toFinset.mp (held 49 (by decide))
 have rightt:q 74∈places 74:=List.mem_toFinset.mp (held 74 (by decide))
 have rightGood:member rightTree (rightMark (q 49) (q 74))=true:=(List.all_eq_true.mp (List.all_eq_true.mp rightDomain _ rights) _ rightt)
 have paid:=certificateSound 24 20480 102489 (by decide) leftTree rightTree _ _ leftGood rightGood compactDualGeometry
 simp only [priced,leftMark,rightMark] at paid
 simp only [donors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 nlinarith only [paid]

theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 25+44730+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 25:=by
 have shape:labels 25=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 25 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 25 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 25 i s=(if i∈donors then fees i s else 0):=by decide +kernel
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 25 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 25 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 25) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 25 chart.scale (chart.low 25) 44730 20480 0 0 q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 25+44730=102489:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired.D25
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner0: ∀k:Fin 9,(places (tile 0 k)).all (fun s=>decide (chart.salary (tile 0 k) s ≤ ro (tile 0 k)+co s+fourCharges (tile 0 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner1: ∀k:Fin 9,(places (tile 1 k)).all (fun s=>decide (chart.salary (tile 1 k) s ≤ ro (tile 1 k)+co s+fourCharges (tile 1 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner2: ∀k:Fin 9,(places (tile 2 k)).all (fun s=>decide (chart.salary (tile 2 k) s ≤ ro (tile 2 k)+co s+fourCharges (tile 2 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner3: ∀k:Fin 9,(places (tile 3 k)).all (fun s=>decide (chart.salary (tile 3 k) s ≤ ro (tile 3 k)+co s+fourCharges (tile 3 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner4: ∀k:Fin 9,(places (tile 4 k)).all (fun s=>decide (chart.salary (tile 4 k) s ≤ ro (tile 4 k)+co s+fourCharges (tile 4 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner5: ∀k:Fin 9,(places (tile 5 k)).all (fun s=>decide (chart.salary (tile 5 k) s ≤ ro (tile 5 k)+co s+fourCharges (tile 5 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner6: ∀k:Fin 9,(places (tile 6 k)).all (fun s=>decide (chart.salary (tile 6 k) s ≤ ro (tile 6 k)+co s+fourCharges (tile 6 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner7: ∀k:Fin 9,(places (tile 7 k)).all (fun s=>decide (chart.salary (tile 7 k) s ≤ ro (tile 7 k)+co s+fourCharges (tile 7 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner8: ∀k:Fin 9,(places (tile 8 k)).all (fun s=>decide (chart.salary (tile 8 k) s ≤ ro (tile 8 k)+co s+fourCharges (tile 8 k) s))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem uncappedOriginal74factorialPhysicalScore(q:Board)(held:chart.frame.holds q):DelacorteNinePhysical.physical q≤298864:=by
 by_contra! contra
 have hi:298865≤DelacorteNinePhysical.physical q:=by omega
 have within:=improvingBoardsUseOnlyThe1331GenuineEdges q held hi
 have bills(d:ℕ)(hd:d∈Icc 1 40): chart.low d+globalDividend d+(∑i,globalFees d i (q i))≤bank chart.scale chart.pay q d:=by
  have real:=genuineBillForOneDivisor chart q freeChairs (by decide) held chairs allBills d hd
  by_cases h10:d=10
  · subst d
    simpa [globalDividend,globalFees] using D10.trueBankFromThisDonor q held within
  by_cases h15:d=15
  · subst d
    simpa [globalDividend,globalFees] using D15.trueBankFromThisDonor q held within
  by_cases h23:d=23
  · subst d
    simpa [globalDividend,globalFees] using D23.trueBankFromThisDonor q held within
  by_cases h25:d=25
  · subst d
    simpa [globalDividend,globalFees] using D25.trueBankFromThisDonor q held within
  simpa [globalDividend,globalFees,h10,h15,h23,h25] using real
 have byRow(j k:Fin 9):(places (tile j k)).all (fun s=>decide (chart.salary (tile j k) s ≤ ro (tile j k)+co s+fourCharges (tile j k) s))=true:=by
  fin_cases j
  · exact jointOriginalOwner0 k
  · exact jointOriginalOwner1 k
  · exact jointOriginalOwner2 k
  · exact jointOriginalOwner3 k
  · exact jointOriginalOwner4 k
  · exact jointOriginalOwner5 k
  · exact jointOriginalOwner6 k
  · exact jointOriginalOwner7 k
  · exact jointOriginalOwner8 k
 have wages(i:Cell): (0:ℤ)+prize chart.scale chart.pay i (q i) ≤ ro i+co (q i)+(∑d∈Icc 1 40,globalFees d i (q i)):=by
  rw [zero_add,chart.trueSalary i (q i) menus,trueFeesSum]
  let j:Fin 9:=⟨i.val/9,by omega⟩
  let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
  have e:tile j k=i:=Fin.ext (by dsimp [j,k,tile];omega)
  have h:=byRow j k
  rw [e] at h
  exact of_decide_eq_true (List.all_eq_true.mp h (q i) (List.mem_toFinset.mp (within i)))
 have joint:=wholeOriginalSpatialInvoice q chart.scale chart.pay globalFees ro co chart.low (fun _=>0) globalDividend wages bills
 have sc:chart.scale=256:=rfl
 simp only [Finset.sum_const_zero,add_zero,sc] at joint
 have total:=jointPhysicalTotal
 have correct:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.OriginalFarSevenMark36At73And40At17And20At70.Paired
end

section
namespace RealPrintedTwentyAndThirtyRemainingFarGrid
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical ElevenPhysicalPinsNearBoard.RealNineGridDual ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal
theorem newTruePhysicalRoom : H2 :=by
 intro q a b c _flat x y z ht
 let w:=q.trans finProdFinEquiv
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have real:physical w=OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1):=unflatten q
 have pay : OriginalFarSevenMark36At73And40At17And20At70.chart.frame.holds w := by
   intro i hi
   change i ∈ ({19,35,39,47,59,71,79}:Finset (Fin 81)) at hi
   simp only [Finset.mem_insert,Finset.mem_singleton] at hi
   rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact ht
   · exact x
   · exact y
   · exact z
   · exact ra
   · exact rb
   · exact rc
 rw [← real]
 exact OriginalFarSevenMark36At73And40At17And20At70.Paired.uncappedOriginal74factorialPhysicalScore w pay
end RealPrintedTwentyAndThirtyRemainingFarGrid
end

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := RealPrintedTwentyAndThirtyRemainingFarGrid.newTruePhysicalRoom
